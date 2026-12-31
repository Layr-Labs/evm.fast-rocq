From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0119 ProofBatch0120 ProofBatch0020 ProofBatch0005 ProofBatch0161 ProofBatch0162 ProofBatch0154 ProofBatch0007 ProofBatch0040 ProofBatch0047 ProofBatch0054 ProofBatch0051 ProofBatch0012 ProofBatch0112 ProofBatch0039 ProofBatch0003 ProofBatch0152 ProofBatch0069 ProofBatch0068 ProofBatch0011 ProofBatch0034 ProofBatch0001 ProofBatch0153 ProofBatch0151 ProofBatch0158 ProofBatch0041 ProofBatch0159 ProofBatch0160 ProofBatch0156 ProofBatch0014 ProofBatch0157 ProofBatch0155 ProofBatch0043 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0044 ProofBatch0021 ProofBatch0065 ProofBatch0002 ProofBatch0009 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0026 ProofBatch0058 ProofBatch0023 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0145 ProofBatch0134 ProofBatch0129 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0028 ProofBatch0077 ProofBatch0024 ProofBatch0139 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0053 ProofBatch0089 ProofBatch0128 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0087 ProofBatch0086 ProofBatch0131 ProofBatch0146 ProofBatch0061 ProofBatch0025 ProofBatch0144 ProofBatch0032 ProofBatch0029 ProofBatch0052 ProofBatch0070 ProofBatch0130 ProofBatch0078 ProofBatch0076 ProofBatch0074 ProofBatch0060 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0085 ProofBatch0075 ProofBatch0135 ProofBatch0062 ProofBatch0037 ProofBatch0073 ProofBatch0046 ProofBatch0118 ProofBatch0141 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0113 ProofBatch0111 ProofBatch0055 ProofBatch0056 ProofBatch0049 ProofBatch0072 ProofBatch0117 ProofBatch0038 ProofBatch0050 ProofBatch0071 ProofBatch0127 ProofBatch0008 ProofBatch0079 ProofBatch0143 ProofBatch0105 ProofBatch0096 ProofBatch0101 ProofBatch0102 ProofBatch0124 ProofBatch0097 ProofBatch0109 ProofBatch0064 ProofBatch0103 ProofBatch0104 ProofBatch0132.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia List Relations ZArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
Module QdXT.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QrR Qkw QcJJ QcJL QcJM QoU QcJR QcJQ QdUw QdXP QdXQ QdXR QdXS.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtB.
Local Abbreviation spec_ok F:=(@QdW.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yco ->w2n(d+n2w 9)%w+1<=w2n p<=Yco+9 ->a<=7070000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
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
match goal with P:YMW _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Yco/\w2n st9+1<=w2n p<=Yco+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Yco in*;lia);lia]);assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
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
End QdXT.
Module QdXU.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QrR Qkw QcJJ QcJL QcJM QoU QcJR QcJQ QcJS QcJT QcJU QcJV QcJa.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtB.
Import QcJb QdUw QdXT QdXM QdIX QdXN.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdIV.spec_ok list_tail s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdIX.body_ok list_tail s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(Cap u R))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdXU.
Module QdXV.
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
Import Qb5 QaR Qe3 QT QN QQ QdW QcO Qgr Qdq Qfe QAQ QAR QdIR QaA QJ QbY QaT Qbh Qau QaE QcIx QcJ1 QdEo QcJb QdIS Qcb QcIy QdEF Qcy QRM Qae Qaw Qbk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybr:=(Qb5.Ybr).
Import QdIU.
  Import QdXO QdXU QdXN.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybr s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YPc _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->Yk6r caller bs low arr ->Ybr(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkLp caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaJ]) ->exists r,YaU caller bs row r/\YaC caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk44 caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaJ]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaJ]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qau.Yq r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qau.Yq r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YKr X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yhs9 X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YkLj YeR)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaW in Work;exact(N.le_trans _ _ _(YkLi _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkLq start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdG0.YkBN input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yab _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdXV.
Module QdXW.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qmo Qgr QdOc QdOh QdSK QdSY QdSZ FrameIterationWork QJ.
Open Scope N_scope.
Import QdPV QdWg.
Import QdXL QdKM QdXV.
Definition YlBN:=replaced union_phases AccessCheck Ykbj.
Lemma YlBO:YKT YlBN.
Proof. exact(YD4 _ _ _ union_phases_ok Ykbm). Qed.
Definition YlBP:=replaced YlBN AccessList QdXV.few_list_literal.
Lemma YlBQ:YKT YlBP.
Proof. exact(YD4 _ _ _ YlBO QdXV.access_list_few). Qed.
Definition union_quote:=QdOc.clock_quote(Ykpi(YhxY YlBP)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YXy baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(YlAb _ YlBQ). Qed.
Print lowered_bound.
Eval vm_compute in(YhxY YlBP,QdXV.few_list_literal).
End QdXW.
Module QdXX.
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
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcO Qgr QlF QAQ QaR QbY QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QyA QBw QtT Qrb QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QAW QB5 QBM QyA QBR.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y2Z cached.
Proof.
refine(Ykb8 refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Definition YlBR:N:=Eval vm_compute in match Ykdj table_limit QBw.set_price(over cached)YWt with Some n=>n|None=>0 end.
Lemma YlBS:Ykdj table_limit QBw.set_price(over cached)YWt=Some YlBR/\dead_cost replay<=YlBR.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Ykdj QBw.set_price over YWt YlBR cached.
Theorem YlBT:phase_ok StateRoot YlBR.
Proof.
refine(Ybn _ _ _(Yae _ _ YkLk(Yae _ _ cached_prices_ok(Yae _ _ YkNr(funded_mpt _ Ykdx))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaW in Work;exact(N.le_trans _ _ _(YkLi _ _ en j Z Work)(proj2 YlBS)).
- refine(funded_root_paid replay en table_limit QBw.set_price YWt(over cached)_(Counts en At _)_ _ _ _(proj1 YlBS)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(reached_trans _ _ _ _ _ _ At As)).
Qed.
Print YlBR.
End QdXX.
Module QdXY.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qmo Qgr QdOc QdOh QdSK QdSY FrameIterationWork QJ.
Open Scope N_scope.
Import QdPV QdWg.
Import QdXL QdXW QdXX.
Definition YlBU:=replaced YlBP StateRoot YlBR.
Lemma YlBV:YKT YlBU.
Proof. exact(YD4 _ _ _ YlBQ YlBT). Qed.
Definition union_quote:=QdOc.clock_quote(Ykpi(YhxY YlBU)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YXy baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(YlAb _ YlBV). Qed.
Print lowered_bound.
Eval vm_compute in(YhxY YlBU,YlBR).
End QdXY.
Module QdXZ.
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
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka.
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
Import Qbb QT Qao QN QQ Qa6 QuP QbY QcX Qab.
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
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 QdUD.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu witness_rate root start(QfM.Ybu hot_layers) ->List.Forall(Ycq lean_rate root start)hot_rows.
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
Definition split_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(hot_rows++Ykf0 lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->Yw6 root start f args out) ->List.Forall(Ycq lean_rate root start)R ->Yyg lean_rate m R split_all=Some n ->YbF lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YkiC s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YDW(YJk lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YJk in Q.
destruct(walk_ok lean_rate _ Yfb R root start A(YjR root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yb8 YlO in Yyg lean_rate m(split_rows m)split_all.
  Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=Yb8 gs in Yyg lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu witness_rate root start(QfM.Ybu hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ Check).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykf2 _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YNm[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yfb(exit_rows m)200[]Ybq.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Lemma revert_exit_checked:Yei(exit_cost(Yb8 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)lower_given ->YbF lean_rate root start Ybq revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yfb _ root start(Yi1 _ _ _ G) (YjR root start)_ 200%nat _[]_ s(YeG _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor].
- intros x a v A;discriminate A.
Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->YAy lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _ Given(Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu witness_rate YR s(QfM.Ybu hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,mark_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO mark_flat mark_checked Gm B). }
pose proof(YHA _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya9 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yeq _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya9 YR s)new_given).
{ constructor;[|exact G].
refine(Yeq _ _ "incorporate_child_on_success" YNw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya9 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yeq _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya9 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Ye2 Ybq) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ye2 Ybq)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(mark_select+5))eq_refl _).
refine(YX7 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdXZ.
Module QdXa.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA QeI.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QQ QdP QG5 QAZ QgA Qet.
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
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qdq Qfe Qa3 Qki Qdu QcL QfM QJ1 QtY QpF Qtw.
Import Qtw.
Open Scope N_scope.
Import ListNotations.
Import Qn9 QI3 Qfg.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QfM QdUF QMO.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)rate cheap) ->YAy rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR dear) ->YAy rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear terminal YCx(YCx+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi Split)(Yae _ _(Yae _ _(Yae _ _ Dear Done)YkgK) (Yae _ _ YcE(YkfU _ 3(Yae _ _ YcE YeR)))))).
intros input ctxt s0 k((D&Rounds) & ((Row&Fin) &Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold Ye7 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkfT input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YkgG 98 cheap dear terminal rate ltac:(lia)Pay(YkkT input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)Row Fin _ _ _ Fund).
intros s t q Me G;exact(YkgH s t q Me G).
Qed.
Import Quh QtG QdUD QdXZ QdUE.
Definition low_total:N:=Eval vm_compute in ledger_total 98 YkkZ done_exit revert_exit YCx(YCx+98).
Theorem low_frames:YjJ Yfe ->YAy lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 YkkZ done_exit revert_exit YCx(YCx+98)).
refine(system_rated_frames _ _ _ _ _ _(done_rate G)(revert_dear Ywz G)(finished_dear Ywz G));vm_compute;discriminate.
Qed.
End QdXa.
Module QdXb.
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
Import QN QT QaP QJ QG QaT Qke QbX QaEw QhS QaA Qab.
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
Import QN QT QG Qe7 QfA QcN QcO Qgr QJ QcL QfM.
Import QdOq QdPH Qki QkB QHh QdKj QcN Qgr QJ Qxb.
Import QcO FrameIterationWork QsT QtJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QGY Qx7 QkB QdXa QdUD QdUC Qta Qki QHh.
Lemma sign_check:Yei(Ykgq lean_rate(Ykeg YlO))Ykgx=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykgq Ykeg.
Theorem delegation_paid_lower:YkhX ->covered_starts(fun _ _ s0 k=>YbF lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Ykgx).
Proof.
intros O;refine(Ybn _ _ _(Yae _ _ O Yl5K));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(Ya9(Yh guestFn_set_delegation)s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(Ykgv(Yh guestFn_set_delegation)s lean_rate(Ykeg YlO)_ Ykgx(YeG _ _ sign_check)s(reached_root _ _)).
exact(Ykej _ _ _(YHA(Yh guestFn_set_delegation)s YlO Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",Ykgx)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (YiL Yrj)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (YiL Yrj)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ya9 root start)Yrj ->YbF lean_rate root start(Yh guestFn_run_frames)low_total ->YbF lean_rate root start(Yh guestFn_set_delegation)Ykgx ->Ycu lean_rate root start(Ybu low_rows).
Proof.
intros G R D;refine(YksG lean_rate root start[] (YiL Yrj)chain_names(Yz1 root start Yrj G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(Yz8 lean_rate root start[(strlit "set_delegation",Ykgx)]_ _ _ _);[refine(Yz8 lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Yfth as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya9 QG.entry_call start)Yrj/\Ycu lean_rate QG.entry_call start(Ybu low_rows)).
Proof.
intros A C;pose proof(low_frames(Ykhz(Y2T YR _ _ A)C))as R.
pose proof(delegation_paid_lower(Yki0(Y2T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Ybn _ _ _(Yae _ _(YksX A C)(Yae _ _ R D))).
intros input ctxt s0 k(G&Hr&Hd);cbv zeta;pose proof(YksR _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdXb.
Module QdXc.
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
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG.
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
Import Qtm Qmi QzZ Qaw QOy QMq QSE Que.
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
Import QG QN QaN QcU QJ Qab Qaw Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QG QN QJ QaT Qau Qat Qab ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 Qgj QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcN QcO Qdq QcH Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QGY QcL QfM QdOq QdPH Qki QkB Qgr QdL8 QdPI QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPU QcH.
  Import QdXb QdXF QdPV QdPW QdJn QGR QdQ5 QdPv QdWe QdXG QyV QdUD.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvC sys ->YbF lean_rate YvC sys YcSq QdXG.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(Ybn _ _ _ QdXG.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YNC witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",QdXG.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (YiL system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (YiL system_list)system_rows YvC with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (YiL system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YWM(row_price[] (YiL system_list)system_rows YvC)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque YiL Yrj low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(Ya9 QG.entry_call start)Yrj ->Ycu lean_rate QG.entry_call start(Ybu low_rows) -> (forall sys,reached QG.entry_call start YvC sys ->Yb0 YvC sys merge_program Y7X) -> (forall sys,reached QG.entry_call start YvC sys ->YbF lean_rate YvC sys YcSq QdXG.system_builder_literal) ->YbF lean_rate QG.entry_call start YvC system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(Ya9 YvC x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykti(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(Yktm _ _ _ _ Rx a). }
pose proof(Yz1 YvC x system_list Gl)as E.
assert(Seed:Ycu lean_rate YvC x(Ybu system_seed))by exact(Yktr _ _ _ _ _ _ _ Yktj(Builder x Rx) (Ykto _ _ _ _ Rx _ _ Rows)).
pose proof(YksG lean_rate YvC x[] (YiL system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(YksF lean_rate YvC x[] (YiL system_list)system_rows YvC system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjq YCP YCf ->YHH ->Yktv ->precise_builder ->YAy lean_rate YvC system_flat.
Proof.
intros G Bl M B;refine(Ybn _ _ _(Yae _ _(low_lists G Bl)(Yae _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
Definition checked_small:N:=Eval vm_compute in Yktx(YkYn system_flat).
Definition tail_small:N:=Eval vm_compute in Yktx(YkYm checked_small).
Lemma small_computed:YWM(YkYn system_flat)checked_small=true/\YWM(YkYm checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdWe.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QdWe.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjq YCP YCf ->YHH ->Yktv ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjq YCP YCf ->YHH ->Yktv ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUo _ _ _ _ _ Sys u r z j At Mu(Yktw _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(YlBI _ u M B U P At));lia.
Qed.
End QdXc.
Module QdXd.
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
Import QU Qab QcE QaN QaX QaE QaP QwT Qau Qm4 QaCl ProtectedGlobal QazY QbBy QazX Qap QaA Qac.
Import QN QT QG QQ QJ Qe7 QfA QcO Qgr Qwh Qzn Qxd Q0x.
Open Scope N_scope.
Import QN QT QG QQ QJ Qe7 QfA QcO Qwh Qzn Qxd Q0x QdIy QdJ8 QdJ9 Qdq Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA QdJG Qjf Qbe FrameIterationWork QG.
Import QU QcE QQ Qrr Qm4 QbC0 QaE QazX QazY QbBy ProtectedGlobal Qbu Qap QaA QbY QbQ.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition restore_list:list(mlstring*N):=[(strlit "htab_set",QdVM.YL2);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match Ydr(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:Ydr(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=Eval vm_compute in 7+(4+restore_pass)*YbN.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbN.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(YkRj++YkRh)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Ydp F(listed restore_list).
Proof.
unfold restore_list;refine(YkRl _ _ _ _ _ _ _ set_declared(QdVM.YVW F)).
refine(YkRl _ _ _ _ _ _ _ del_declared(YLu _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed Ydr Yhvz YaN.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YGL,s)=(r,t) ->r<>Some TimeOut ->source_work YF YGL s=Some k ->k<=4+(4+restore_pass)*YES s.
Proof.
intros M E Good W;refine(YnU YF journal_guard journal_body(fun st n=>mapped st/\n=YES st)restore_pass _(YES s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(YeF _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YES st).
{ destruct(YapM st v Guard Nz)as(snap&len&S&L&Less);unfold YES,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiI journal_body eq_refl(dec_clock st)u _ Run).
+exists(YES u);split;[exact(YapN(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YES s.
Proof.
intros M E Good W;change(evaluate(Seq YGL(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YF(Seq YGL(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaW in W;cbn[work_layer]in W;destruct(evaluate(YGL,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaW in W;destruct(YaD YF YGL s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YES s);lia.
- rewrite<-YaW in W;destruct(YaD YF YGL s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YES s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbN ->YES s<=YbN.
Proof. intros N Le;unfold YES;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->Yb0 QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(YeZC before initial Decl)as(Count&Cap).
destruct(YeZ7 start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfGk start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfGc start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:Yjq(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YcE)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
Print capped_restore_price.
End QdXd.
Module QdXe.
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
Import QU QZ Qab QaN QaX QaP Qau QaCl ProtectedGlobal Qap QaA.
Import QN QT QQ QJ Qe7 QfA Qgr.
Open Scope N_scope.
Import QN QT QQ QJ Qe7 QfA QdIy QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA QdJG Qjf Qbe FrameIterationWork.
Import QU QQ ProtectedGlobal Qap QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QT QU QQ QN Qhi Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QZ QaP.
Import QbJ QaN.
Import Qb5 QmX Qq5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QVM.
Import QdJG.
Definition YlBW:=(strlit "htab_set",QdVM.YL2)::(YkRj++YkRh).
Lemma YlBX {F}:@Ydp F(listed YlBW).
Proof.
unfold YlBW;refine(YkRl _ _ _ _ _ _ _ QdXd.set_declared(QdVM.YVW F)).
exact YLu.
Qed.
Definition union_step:N:=Eval vm_compute in match Ydr(listed YlBW)YkTE with Some n=>n|None=>0 end.
Print union_step.
Lemma union_step_checked:Ydr(listed YlBW)YkTE=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition YlBY:N:=Eval vm_compute in 100+5*union_counted 3145727.
Print YlBY.
Theorem counted_union_work {F}(s:state 64 F)src count n:mapped s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s Yzz(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))YkTE).
assert(Exact:Qb5.Ybr s Yzz(union_counted(YGz count))).
{ set(work:=YF loop+(YF loop+union_step)*YGz count).
replace(union_counted(YGz count))with(declaration_work Yzz(1+(work+2)))by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YGz count+2)))=14+(4+union_step)*YGz count);lia).
apply(YTJ Yzz s(1+(work+2)));intros cap A.
pose proof(YtG _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGP loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YeF F _ YLu(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaal entry(strlit "i")(strlit "cap")YkTE count union_step eq_refl eq_refl eq_refl(@YeF F _ YlBX _ _ union_step_checked)M);unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(YkTN count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
End QdXe.
Module QdXf.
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
Import QT QN QU QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QdB QaO QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QJ.
Open Scope N_scope.
Import QdK0 Qbe QcZ QcE QdL9 QdL4 QVM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCU.
Theorem scan_credit {F} root(start s:state 64 F)count rate:YkZZ root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yeh rate s union_scan(QdXe.union_step+4+60798*YGz count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=Ye6 count-Ye6 i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 QdXe.union_step _ _ _(YGz count)s A M H _).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ QdXe.YlBX _ _ QdXe.union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiI body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiI body Falls _ _ _ B)|].
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdXf.
Module QdXg.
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
Import QT QN QU QZ QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QaA QJ.
Open Scope N_scope.
Import QdK0 Qbe QdL9 QdJG QVM Qb5.
Import lemmas.
Import QdXf Qq5 Qad.
Definition union_allowance n:=QdXe.union_step+14+60798*n+12*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->YkZZ Yzz s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s Yzz(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=QdXe.union_step+4+60798*n+12*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work Yzz(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=QdXe.union_step+14+60798*n+12*(1+w2n Yy));unfold work;lia).
apply(YTJ Yzz s(1+(work+2)));intros cap A.
pose proof(YtG _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGP union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YeF F _ YLu(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached Yzz s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yeh 12 entry union_scan(QdXe.union_step+4+60798*YGz count)).
{ apply(scan_credit Yzz s entry count 12 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTN count n Le Small).
destruct H as(low&Floor);pose proof(YkUm low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q2q Qau QdZ Qnl QlP Qa7 QQ QG QJ Qab Qac QU Qad Qae QT QN QaL QT7 Qnk Qnr Qao Qeg.
Import QdLB.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial Yzz s ->Ya s(strlit "src")(Yq src) ->Ya s(strlit "dst")(Yq dst) ->List.In src rows ->Yav src=Yav dst -> (forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaC s hp dst ->Ydc s hp owns(dst::rows) ->Yj s(Yq src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->Qb5.Ybr s Yzz(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yq src)count n(path_mapped _ _ _ _ M R)_(YkiW initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdXg.
Module QdXh.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ Qae QJ Qaf QQ QY QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qbk Qay QaT Qau Qg2 QU QJ Qeg.
Import alignment.
Import Q2q QaL.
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
Import QN QT QU QQ QaP QhS Qeg QJ Qaf Qms QG Qhi Qgq QY Qae Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import QaZ Qp2 Q0a QZO QaN7 Qnk Qj0 QRM Qo9 QbA QEc QOV Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QeN Qc5p Qb9Q Qb9N Qb9O QwS Qo9 Qnk Qat4 Q0M QdL8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Import SiteTracker QY Qaq QdXg QdLD Qb5.
Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:mapped initial ->reached QG.entry_call initial YBI(set_locals ls(dec_clock s)) ->code s=Yi ->Yh1 s hp owns bs ts arr old others ->List.In off Y03 ->YN(YBt off)(strlit "htab_union_into")args ->QJ.entry_call s(strlit "htab_union_into")args YBI ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))YBI(union_allowance inner_limit).
Proof.
intros M Root C T Off(_& <-)En.
destruct(Ykip off Off)as(bspec&tspec&Ib&Ob&It&Ot&Wd&_).
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
destruct(Ybo s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(Y8r s _ bs off(Yq dst)Bs(conj Dd Sd)),(Y8r s _ ts off(Yq src)Ts(conj Ds Ss))in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Fen:Yl en=Yl s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yq dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yq src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaC en hp dst).
{ change(YaC(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydc en hp owns(dst::rows)).
{ apply(YXa s en hp owns _ Fen);exact(YeWd s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yav src=Yav dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
destruct(YkiY s hp owns bs ts arr _ others src T Isrc)as(n&Cell&Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:mapped initial ->reached QG.entry_call initial union_body en ->Yl en=Yl s ->Ya en(strlit "src")(Yq src) ->Ya en(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yav src=Yav dst ->YaC s hp dst ->Yh1 s hp owns bs ts arr old(o1++dst::o2) ->Yj en(Yq src)24=panSem.Word n ->w2n n<=inner_limit ->Qb5.Ybr en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaC en hp dst)by(change(YaC(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydc en hp owns(dst::rows)).
{ apply(YXa s en hp owns _ Fen);exact(YeWd s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->Yh1 x hp owns bs ts arr old others ->Ykin q=true ->lreach merge_program x q c -> (exists off,List.In off Y03/\q=YBt off/\ forall args ls rt,YN q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YBI ls rt ->reached QG.entry_call initial YBI(set_locals ls(dec_clock c)) ->Qb5.Ybr(set_locals ls(dec_clock c))YBI(union_allowance inner_limit)) \/exists y,reached merge_program x Ywx y/\Ykir owns bs ts arr others y/\lreach Ywx y q c.
Proof.
intros M At T N L.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(Ykio(Ykir owns bs ts arr others)initial(Ykis initial owns bs ts arr others M)Ywx Y03 x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QdXh.
Module QdXi.
Import QaX QaCl.
Import Qe7 QfA QX9 QdJ9 Qgr QbX QdJ8 QdJA Qjf.
Import ProtectedGlobal QaA QbY.
Import Qawn Qa7 Qau QaL Qbi QT QU QQ QN Qhi Qab QaT QJ Qar Qawo QI0 Qeg Qawq.
Import SiteTracker.
Import Qawl Qiq QaP.
Import Qn8.
Import QG QbJ QaN Qb5 QuL Qwq QAk QD2 Q2b Qbr QiH Qgw.
Import Qa5 Qao FrameIterationWork QaI QaR.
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
Import Qab QaN QaX QaP Qau QaCl.
Import QN QT QJ Qe7 QfA QX9 QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf FrameIterationWork QG.
Import QU QQ ProtectedGlobal QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qawn Qa7 Qau QaL Qbi QT QU QQ QN Qhi Qab QaT QJ Qar.
Import Qawo QI0 Qeg Qawq.
Import SiteTracker.
Import Permutation.
Import Qawl.
Import lemmas.
Import Qiq QaP.
Import Qn8.
Import QG QbJ QaN.
Import Qb5.
  Import Qasb.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qar Qau QJ QQ QbX Qab QiG QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qar QaT Qau QU QJ Qeg.
Import alignment.
Import QaL.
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
Import QN QT QU QQ QaP QhS Qeg QJ Qms QG Qhi Qgq Qj0 Qab.
Import alignment.
Import Qh8.
Import Qar Qj0 QRM Qa7 Qau QaT QaX QJ.
Import QrK QeN Qb9N Qb9O Qb9M Qawq Q0M.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ QdLD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXg QdXh.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf2Q owns bs ts arr o b key src(Yl u2) ->evaluate(miss_arm,u2)=(None,w2) ->forall locals2 dw,mapped initial ->reached QG.entry_call initial YBI(set_locals locals2(dec_clock w2)) ->FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->FLOOKUP locals2(strlit "src")=Some(ValWord src) ->Qb5.Ybr(set_locals locals2(dec_clock w2))YBI(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YXJ,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(Yf2T x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf2j x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcF x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YA in Cw;lia. }
destruct(Y2S x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybj x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeG1 in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf2i w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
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
set(P:=fun v=>YID x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YID w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:YhL w1(Yq rb)(n2w 20*n2w 8)%w Q).
{ apply(YWW w1 _ _ P Q);[|apply(Y5R x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(YsI x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:Yiz w1(Yq qt)key)by(apply(YeFy x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YDS w1 rb)by exact(YZH x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf2h w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
set(old':=pre++YdN rb new::post).
assert(ReadyD:YaC fs stop dst).
{ apply(YsI w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(YkiY fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n&Cell&Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdXi.
Module QdXj.
Import QaX QaCl.
Import Qe7 QfA QX9 QdJ9 Qgr QbX QdJ8 QdJA Qjf.
Import ProtectedGlobal QaA QbY.
Import Qa7 Qau QT QU QQ QN Qhi Qab QaT Qaq QJ Qeg Qawq Q7i.
Import SiteTracker.
Import Qawu Qawt Qiq QZ QaP.
Import QbB.
Import QG QHP QbJ QwM QaN Qb5 QaO Qwq QAk QD2 Q2b Qbr QiH Qgw.
Import Qa5 Qao FrameIterationWork QaI QaR.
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
Import QHP QZ Qab QaN QaX QaP Qau Qaq QaCl.
Import QN QT QJ Qe7 QfA QX9 QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf FrameIterationWork QG.
Import QU QaO QQ ProtectedGlobal QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QT QU QQ QN Qhi Qab QaT Qaq QJ.
Import Qeg Qawq Q7i.
Import QwM SiteTracker.
Import Permutation.
Import Qawu Qawt.
Import lemmas.
Import Qiq QZ QaP.
Import QbB.
Import QG QHP QbJ QwM QaN.
Import Qb5 QaO.
  Import Qasb.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau QZ QJ QQ QbX Qab QiG QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 QcY QaT Qau QU QJ Qeg.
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
Import QN QT QU QQ QcY QaO QaP QhS Qeg QJ Qms QG Qhi Qgq Qj0 Qab.
Import alignment.
Import Qh8 QZ.
Import QwM Qj0 QRM Qa7 Qau QaT QaX QJ.
Import QeN Qawu Qawt Qb9N Qb9O Qb9M Qawq Qra Q0M.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9J QZ QHP QwM QbJ Q7i QdLD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXg QdXh QbB QdXi QdPI.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YR3 owns bs ts arr o b(Yl s) ->lreach YYt s site c ->YN site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YBI ls rt ->mapped initial ->reached QG.entry_call initial YBI(set_locals ls(dec_clock c)) ->Qb5.Ybr(set_locals ls(dec_clock c))YBI(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YYt in At.
destruct(QeN.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeGG s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeGI _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yl u0=Yl en)by exact(YDy(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9L.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2T x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2S x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf2R x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Y91 en ow Src)by exact(Yf2B x0 en ow Src Dm Mm Iv).
destruct(Yf2M en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeGE eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf2Q owns bs ts arr o b key src(Yl u)).
{ destruct(Yf2T en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2U en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YMn in Reach.
destruct(QeN.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf2W u _ _ _(proj1 Mu)A)as(-> &bw' &key' &Lbw&Ek&Lt2&Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yl g0=Yl eg)by exact(YwX eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YIH m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold YeG9 in Rest.
destruct(QeN.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YI _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yl z2=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y7s by congruence;rewrite Y7s by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y7s by discriminate;rewrite Yf2a;reflexivity. }
clearbody z2.
destruct(QeN.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(Yksc _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(QeN.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YI _ _ _ _ Br M2)as Mw.
destruct(Yf2X w2 _ _ _(proj1 Mw)Into)as(_&dw&sw&Ldw&Es&Ld&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybf(strlit "s")(If YQO miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.
intros Mi Ren.
change(evaluate(If YQO miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YQO=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YQO;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(YcZ _ _ _ _ Br)as(zv&EvalZ& ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as<-.
assert(Edw:dw=val)by(rewrite Yf2a in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YID x0 h others v/\~Src v/\v<>Yq q1)in Ov.
destruct(Y2S x0 h owns bs ts arr old others bw Tx Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Values:Yp6 x0 bw P).
{ pose proof(Yf2N x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:Yp6 eg bw P)by(apply(Yf2Y x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YMw eg g0 _ Run2)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YOr eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q&Iq&Aq2&Bq&Rq2) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(YkiY x0 h owns bs ts arr old others qs Tx Iqs)as(n&Cell&Le).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite<-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st)in*end.
assert(Fx0:Yl en2=Yl x0)by(change(Yl z2=Yl x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(inner_credit initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq2 Tx _ Le).
+unfold Ya;rewrite Aqs;exact Lsrc.
+unfold Ya;rewrite Aq2;exact Ld.
+change(Yj(Yl en2) (Yq qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdXj.
Module QdXk.
Import QaX QaCl.
Import Qe7 QfA Qwh Qzn Qxd QX9 Q0x QdJ9 Qgr QbX QdJ8 QdJA Qjf.
Import ProtectedGlobal QbY.
Import Qa7 Qau QT QQ QN Qhi Qab QaT QJ Qaf QY Qeg Qawq.
Import SiteTracker.
Import Qiq QaP.
Import Qac.
Import QG QbJ QaN QuL Qwq QAk QD2 Q2b Qbr QiH Qgw.
Import Qa5 Qao FrameIterationWork QaI QaR.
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
Import Qaf Qab QaN QaX QaP Qau QaCl Qac.
Import QN QT QJ Qe7 QfA Qwh Qzn Qxd QX9 Q0x QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf QY FrameIterationWork QG.
Import QQ ProtectedGlobal QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QT QQ QN Qhi Qab QaT QJ Qaf QY.
Import Qeg Qawq.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import Qac.
Import QG QbJ QaN.
  Import Qasb QlF.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau QJ Qaf QQ Qac QY QbX Qab QiG QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 QaT Qau QJ Qeg.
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
Import QN QT QQ QaP QhS Qeg QJ Qaf Qms QG Qhi Qgq QY Qj0 Qab.
Import alignment.
Import Qh8.
Import QaZ Qj0 Qa7 Qau QaT QaX QJ.
Import QeN QdL7 Qb9K Qc5o Qb9Q Qb9N Qb9O Qb9M QwS Qo9 Qawq Q0M QdL8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9P QbJ QdLD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBI:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXg QdXh QdXj QdPI.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->Yh1 x hp owns bs ts arr old others ->YUB x hp old others Src bs ts bw ow ->Yb0 merge_program x YBI(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Ykii x YBI u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(Ykim x u L)|].
assert(Ns:Ykin site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En Root)|].
destruct(Yksg initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(YBt off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(Ykia _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Yksf y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb9P.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(reached_trans _ _ _ _ _ _ Ry(reached_trans _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YJ _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 Yksh)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YR3 owns bs ts arr o b(Yl st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Yur _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhUE merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf2d initial owns bs ts arr _ _ M(Qb9O.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)) (dec_clock a)z r(reached_trans _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf2H e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf2H e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(YkiV _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(reached_trans _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
*rewrite(Yf2H e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf2H e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End QdXk.
Module QdXl.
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
Import QU Qab QaN QaX QaP Qau QaCl ProtectedGlobal Qap QaA.
Import QN QT QQ QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x.
Open Scope N_scope.
Import QN QT QQ QJ Qe7 QfA Qwh Qzn Qxd Q0x QdIy QdJ8 QdJ9 Qgr.
Open Scope N_scope.
Import QbX QdJ8 QdJA QdJG Qjf Qbe FrameIterationWork.
Import QU QQ QdIr ProtectedGlobal Qap QaA QbY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa7 Qau QT QU QQ QN Qhi Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import QbJ QaN.
Import Qb5 Qq5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkRj++YkRh)).
Import QmH Qasb QVM QlF.
Open Scope N_scope.
Import QdL8.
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
Lemma priced_env:Yb0 merge_program s Yzz n ->@Yik F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=Yzz).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yzz,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;exact Sites.
- destruct(decide(f=strlit "htab_set"))as[->|S].
+vm_compute in D;injection D as<- <- <-.
change(Some 6349299548827=Some k)in P;injection P as<-.
exact(YdP _ _ _ _(QdVM.YVW F)).
+exact(YdP _ _ _ _(YLu _ _ _ _ _ D(merge_listing f k _ P N S))).
Qed.
Lemma price_round:Yb0 merge_program s Yzz n ->Yb0 merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YQL merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:Yb0 merge_program s Yzz n ->outer_entries s M ->Yb0 merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:Qb5.Ybr u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in*.
assert(Exact:Qb5.Ybr u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YF(While merge_guard merge_round)+(YF(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTO;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTO;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGP _ finish _ 2 x Mx);[|exact(@YeF F _ YLu finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye5H c)Le)].
refine(@Ye5I F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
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
assert(S3:YF(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->Yb0 merge_program s Yzz n ->outer_entries s M ->Qb5.Ybr s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YSN;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(price_stage M Sites Outer). }
pose proof(YQL merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in*;lia.
Qed.
End Budget.
End QdXl.
Module QdXm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qe7 QfA QcN QcO Qgr Qwh Qzn Qxd QX9 Q0x.
Open Scope N_scope.
Import QaA Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QY QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QX9 Q6e QdL8 QdPI QdPN.
Open Scope N_scope.
Import QdWx QdWw QdTe QdTf QdPO QfA.
Import finite_map.
Import mlstring.
Import QdWz Q0M Qac.
Import words.
Import QdXk QdXg QdXl QdQ3 QcO Qdq Qfe QdPV.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y7X.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YlBZ:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma YlBa:priced_merge(union_allowance inner_limit)inner_limit=YlBZ.
Proof. vm_compute;reflexivity. Qed.
Theorem YlBb:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->Qb5.Ybr s merge_program YlBZ).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(system_merge_seeded YcE YeR))).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&Fc&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(merge_union_credits _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(Yksi _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_&Outer).
rewrite<-YlBa.
exact(priced_merge_work s(union_allowance inner_limit)inner_limit(path_mapped _ _ _ _ M Site)Un Outer).
Qed.
Definition YlBc:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvC sys ->Yb0 YvC sys merge_program YlBZ).
Theorem YlBd:YlBc.
Proof.
refine(Ybn _ _ _ YlBb).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print YlBZ.
End QdXm.
Module QdXn.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaN.
Import extra.
Import Qa3W Qa2Y QjF Qa6.
Import lemmas.
Import Qa6 Qaz.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ Qa6f Qa6g Qam QN.
Import Qa6m Qa6j QqT QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbY QT QN QQ QJ QqT Qa6g QaN Qa2j Qa5o Qa5B QU Qa5n Qn1.
Import Qc2 Qao QlW QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ Qaz QaN QJ Qn1 Qc2 Qac Qa6f Qa6g QqT Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlBe:=881.
Theorem YlBf {F} (s t:state 64 F)ev balance q r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybb(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb3s,s)=(None,t) ->exists left,memory t(ev+n2w 64)%w=panSem.Word left/\w2n left+pair_fee(w2n q)=w2n balance/\w2n q<=YlBe.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Run&_& ->).
change(match eval s Yb3r with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb3u s q r QR)in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YZe entry mid ev balance(n2w(pair_fee(w2n q)))ret Ev eq_refl Gas Run)as(left&Cell&Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold YlBe;lia]].
Qed.
Lemma YlBg {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->eval charge(Ybb(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb3s,charge)=(None,paid) ->evaluate(length_guard,paid)=(None,at_call) ->entry_call at_call(strlit "bn254_pairing_check")Yb3w pc ls rt ->pc=Yh guestFn_bn254_pairing_check/\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q/\w2n q<=YlBe.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(Yb3x _ _ Guard);subst at_call.
destruct(YlBf _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left&_&_&Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(QaZ.YyN _ _ _ _ E))).
destruct Entry as(vs&Args&Look&_).
change(Yb3w)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition YlBh {F} (s:state 64 F):=exists ev balance q rem,code s=Yi/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord balance) /\ FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\ pair_fee(w2n q)<dimword 64/\w2n balance<=30002500.
Definition YlBi {F} (s:state 64 F):=forall caller,caller_path Y9j Yxz caller YmG s ->exists charge paid,YlBh charge/\evaluate(Yb3s,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition YlBj {F} (s:state 64 F):=exists ev bal,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma YlBk {F} (s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->YlBj s ->YlBj t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ybb in Read|-*;cbn[eval]in Read|-*.
rewrite(YdJ s _ _ _ Ev)in Read;rewrite(YdJ t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YlBl {F} (s caller:state 64 F)n:mapped s ->Yb50 s n ->w2n n<=2^32 ->YlBj s ->caller_path Y9j Yxz caller YmG s ->exists charge paid,YlBh charge/\evaluate(Yb3s,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb52 _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YlBk s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply Yb4i;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition YlBm {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 96)%w/\Yj s msg 96=panSem.Word n/\ memaddrs s(ev+n2w 64)%w/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma YlBn {F} (s:state 64 F):mapped s ->YlBm s ->YlBi s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(YlBl s caller n M).
- exists msg;split;[exact(Ye1 _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(Ye1 _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 112=panSem.Word msg/\ Yj s msg 96=panSem.Word n/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma frame_values_preserved {F} (s t:state 64 F):Yx t=Yx s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yx in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in*;rewrite Mem,Gl;auto 8.
Qed.
Theorem YlBo {F} (s:state 64 F):mapped s ->frame_values s ->YlBi s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YT7 s(YfK(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye1 s ev 112 msg Ev DM Msg)as M.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YT7 st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybh st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb50 s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb52 _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5C charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YlBn s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QdXn.
Module QdXo.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QRi QRh Qa2Z Qa2d Qa2u QbQ Qap Qbu Qq5 Qb5 QU Qa9Z Qa9i Qa3c Qa3W.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QRh QRi QJ Qa3b Qa2u QbQ Qa3d Qa3W Qbu QaA Qap QQ QaN Qa68.
Import extra.
Import Qa69 Qa3W Qa3b Qa2Z Qa2d Qa6C Qa2Y QjF Qa6.
Import lemmas.
Import alignment.
Import Qa6b Qa6Y Qbp Qa6B QbY Qa9l Qa9c Qa9k Qa6d Qa6e Qa6S QFQ QTe.
Import Parameters SourceSemantics.
Import Qfy QaJN QuB QaJP QaJO QaJQ.
Import Base Classical.
Import words alignment.
Import list.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QQ Qbu Qfy QdW QsF.
Import QdJK QsF QdIn QbQ Qfc.
Import QbQ Qa5U QdJL Qii Qbp Qa69 Qa3d Qa68 Qa6B Qa6d QTe QdJa Qa3b.
Open Scope N_scope.
Local Opaque evaluate source_work.
  Definition YlBp:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition YlBq:state2:=List.fold_left(take trial_text)YlBp YkWb.
Definition YlBr:N:=586759.
Example rotate_checked:option_map rc(plan_price trial_text YlBq 420 Yain[])=Some YlBr.
Proof. vm_compute;reflexivity. Qed.
Lemma YlBs F:good F YlBq.
Proof. unfold YlBq;apply(plan_good F trial_text(trial_text_ok F));exact(YkWd F). Qed.
Lemma YlBt {F} (st:state2)n p c:good F st ->option_map rc(plan_price trial_text st n p[])=Some c ->@Yb9 F YF p c.
Proof.
intros[Env All]B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p[])as[o|]eqn:B;[|discriminate B0];injection B0 as<-.
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YlBu {F}:@Yb9 F YF Yain YlBr.
Proof. exact(YlBt YlBq 420 Yain YlBr(YlBs F)rotate_checked). Qed.
Local Opaque YlBr.
Definition YlBv:N:=1+(913789+YlBr).
Definition YlBw:N:=1000+YlBv.
Theorem YlBx {F} (s:state 64 F)a b qb n lead inv v:n<13 ->YaUF lead inv ->YBl a b ->YBl qb a ->YBl qb b ->YbOr s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->Y0Z s a 13 v ->Qb5.Ybr s YLT YlBv.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(Yait s a v Slot Cert)as[fuel Index].
apply(YGP(panLang.While YSr division_iteration)Yain 913789 YlBr s(proj1 Ctx)).
- exact(YbPJ s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YlBu F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YlBy:=YF YOc+(YF YOc+(before+YlBw))*14.
Hypothesis Before:@Yb9 F YF(before_mark YazM YFe)before.
Hypothesis Finish:@Yb9 F YF Yb3f finish.
Hypothesis Start:@Yb9 F YF(before_mark Yb3d Qa6B.inverse_body)start.
Local Opaque YFe YLT YaN YAd source_work evaluate.
Lemma YlBz(s t:state 64 F)r k:mapped s ->YbOz s ->evaluate(YFe,s)=(r,t) ->r<>Some TimeOut ->source_work YF YFe s=Some k ->k<=before+YlBw.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3P _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YlBw,YlBv in*;lia.
- destruct(Yb3O _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaD YF YLT u)as(j&J).
destruct(Yao6 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbP0 _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YlBx u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YlBw,YlBv in*;lia.
Qed.
Lemma YlC0(s t:state 64 F)r k:mapped s ->YbPR s ->evaluate(YOc,s)=(r,t) ->r<>Some TimeOut ->source_work YF YOc s=Some k ->k<=YlBy.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPR st/\n=1+YX3 st).
assert(B:k<=YF YOc+(YF YOc+(before+YlBw))*(1+YX3 s)).
{ eapply(YnU YF YazI YFe inv(before+YlBw));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcAA _ _ _ _ _ _ _ Init)as At.
assert(A:YbOz(dec_clock st))by(apply YbPS;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YlBz(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb01 _ _ _ Run)].
exists(1+YX3 u);split.
- pose proof(YbPP(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YX3(dec_clock st)=YX3 st).
{ unfold YX3;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YaiS;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YI _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPU(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YlBy;pose proof(YazK s);nia.
Qed.
Local Opaque YOc Yb3f.
Lemma YlC1(s t:state 64 F)r k:mapped s ->YbPR s ->evaluate(Yb3e,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb3e s=Some k ->k<=1+YlBy+finish.
Proof.
intros M I E NT W;rewrite Yb3g in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(evaluate(YOc,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaD YF YOc s)as(j&J).
pose proof(YlC0 _ _ _ _ M I Loop NT J);rewrite<-!YaW,J in W;injection W as<-;change(1+j<=1+YlBy+finish);lia.
- destruct(YaD YF YOc s)as(j&J).
pose proof(YlC0 _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaD YF Yb3f mid)as(h&H).
pose proof(Finish mid r t h(YI _ _ _ _ Loop M)E NT H).
rewrite<-!YaW,J,H in W;injection W as<-;change(1+(j+h)<=1+YlBy+finish);lia.
Qed.
Theorem YlC2(s t:state 64 F)r k:mapped s ->YcAD s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YF Qa6B.inverse_body s=Some k ->k+1<=start+(1+YlBy+finish).
Proof.
intros M Init E NT W;exact(Yb3c _ _ _ _ start(1+YlBy+finish)s r t k Yb3h Start ltac:(lia) (fun u P Mu r' t' j=>YlC1 u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YlC3(s t:state 64 F)r k:mapped s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YF Qa6B.inverse_body s=Some k ->k+1<=start+(1+YlBy+finish).
Proof.
intros M E NT W;apply(YlC2 s t r k M);try assumption.
intros u Path;destruct(YcAL s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YSa List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbPX st u hp Map Ptr Init)as Dom.
assert(Space:Yb2t hp).
{ split;[exact(proj1(YCt _ Dom))|split;[rewrite(YcAN hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YKR hp Dom)]]. }
refine(YcAF u hp _ Space(Yb3l st u hp(YcAP st hp ls Dom Loc)Init)).
exact(Qac.path_mapped _ _ _ _ Map(YPy _ _ _ _ _ Init _ _(reached_root Yb2w st))).
Qed.
End Sharp.
Definition YlC4:N:=Eval vm_compute in start_price+(1+YlBy before_price+finish_price).
Print YlC4.
Section Sound.
Context {F:Type}.
Local Opaque YLE YaN YkWb.
Theorem YlC5:@Yb9 F YF(Yh guestFn_fq12_inv)YlC4.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YlC3 before_price finish_price start_price(YkWf _ _ _ A) (YkWf _ _ _ C) (YkWf _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YlBy before_price+finish_price))with YlC4 in L;lia.
Qed.
End Sound.
End QdXo.
Module QdXp.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbe QbQ QoO QdW Qfc QHK Qyz QdXo.
Open Scope N_scope.
  Definition YZr:=YkVV|+ (strlit "fq12_inv",YlC4).
Lemma YlC6 {F}:@Ydp F(YaN YZr).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(YlN _ _ _ _ _ _ YkVW D YlC5).
Qed.
Definition YlC7:list row:=Eval vm_compute in List.fold_left(more_rows YZr)YkVX([]:list row).
Lemma few_computed:list_eqb YkVa(List.fold_left(more_rows YZr)YkVX[])YlC7=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlC8:List.fold_left(more_rows YZr)YkVX[]=YlC7.
Proof. exact(YkVc _ row_same _ _ few_computed). Qed.
Theorem YlC9 {F}:List.Forall(row_fine F)YlC7.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkVg YZr YkVX YlC6[] (List.Forall_nil _))_ YlC8). Qed.
End QdXp.
Module QdXq.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbY Qap QT QN QQ.
Open Scope N_scope.
Import Qb5 Qbe QJ QqT Qa6g QTe Qa6h Qa2u QaN QbQ Qa6o Qa6p QU QHK QdW Qfc.
Local Opaque evaluate Yi source_work.
Import QdXn QdXp.
  Definition few_pairs:renv:=[(strlit "n_pairs",(0,YlBe))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price YZr YlC7 6000 Yb3z few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Ydp F(YaN m) ->List.Forall(row_fine F)T ->match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->Ybr s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque YZr YlC7 body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlBe ->Ybr s Yb3z few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(YdD x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known YZr YlC7 6000 Yb3z few_pairs few_check_price s YlC6 YlC9 few_computed M K).
Qed.
Definition few_wrapper_price:N:=YMD+YF Yxz+few_check_price+Yb58.
Theorem few_wrapper_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->YlBi s ->Ybr s YmG few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YF Yxz+(few_check_price+Yb58)).
assert(Suffix:forall u,caller_path Y9j Yxz u YmG s ->mapped u ->Ybr u Yxz suffix).
{ intros u Path Mu.
pose proof(YPy _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3w YJW) (YF Yxz+(few_check_price+Yb58))).
apply(Yb56 _ _ _ _ _ few_check_price Yb58 _ Mu).
- intros body ls rt Entry.
destruct(YlBg _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@YeF F _ Y2i _ _ post_price). }
pose proof(Yb3c _ _ _ _ YMD suffix s r t k checker_cut(@YeF F _ Y2i _ _ prefix_price)ltac:(unfold suffix,Yb58;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->frame_values s ->Ybr s YmG few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(YlBo s M V)). Qed.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition word_pair(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=512|_=>False end.
Definition count_state(p:word 64)w0 m(l:env) (w:world) (a:N):Prop:=exists i,i<=m/\w=w0/\ l=[(strlit "p",ValWord p);(strlit "n",ValWord(n2w i))] /\(forall j,i<=j ->j<m ->YjI w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F(strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQn eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Ykd;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[counted]in Hr;rewrite Vm in Hr.
apply(Ye0(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQs by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply Yt2 in H1;cbn[word_cmp]in H1;exact(YkQv _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YAo in H1;exact(YkQw _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YAo in G;cbn[word_cmp]in G;rewrite Yqv in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdQF QdQI QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdTm.
Lemma YlCA w p i c:YjI(stored w(cell p i)c)p i=c.
Proof. unfold cell,YjI,Ygo,stored;cbn[wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YlCB p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=> (0<w2n n/\w2n n<=w2n m/\w2n m<=512) /\YjI w v(w2n n-1)=t/\ (forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\ (forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
  Definition shifting(E:env)c top v vn t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=n-1/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\wg w=g/\YjI w v(n-1)=t/\(i<n-1 ->large(YjI w vn(n-1))).
Definition shifted(E:env)c top m vn n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=m/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\large(YjI w vn(n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in*;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in*;lia|reduce;split;intro G].
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- QdMD.down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(Yl4O F t Tp Tl)QdMD.big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMD.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdMD.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdMD.next_word _ _ S2)as(u&v3& -> &S3);destruct(QdMD.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdMD.next_word _ _ S4)as(v&v5& -> &S5);destruct(QdMD.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdMD.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMD.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(QdMD.down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
- lwalk;fin Hx.
{ change([ValWord(YjI w v(n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w/\exists s,_|- _=>destruct Y as(->&s&Eq&Lf);injection Eq as ->end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(shifting l 100 60000 v vn t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i&Le& -> &Pay&Gu&Tu&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z|- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YkQt in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[exact Gu|split]]]].
- match goal with|- YjI(stored _ _ ?c)_ _=t=>change(YjI(stored u1(cell vn i)c)v(n-1)=t)end;rewrite YkxI by(apply ApartV;lia);exact Tu.
- intros _;match goal with|- large(YjI(stored _ _ ?c)_ _)=>change(large(YjI(stored u1(cell vn i)c)vn(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+rewrite YlCA;change(Ygo u1(v+n2w(n-1)*n2w 8)%w)with(YjI u1 v(n-1));rewrite Tu;exact(Yl4M t _ s Tl Lf).
+rewrite YkxI by(apply YlCB;lia);apply Big;lia. }
apply YkyO in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(shifted l 100 120000 m vn n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(YjI(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell vn 0)by apply Yl4N;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite YkxI by(apply ApartU;lia). rewrite YkxI by(apply YlCB;lia). exact Big. }
clear Le a Pay Big;intros l u2 a(i&Le& -> &Pay&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(YjI(stored _ _ ?c)_ _)=>change(large(YjI(stored u2(cell un i)c)vn(n-1)))end.
rewrite YkxI by(apply ApartU;lia);exact Big. }
apply YkyO in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with|-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with|- large(Ygo(stored _ ?X ?c)_)=>assert(EX:X=cell un 0)by apply Yl4N;rewrite EX at 1;change(large(YjI(stored u2(cell un 0)c)vn(n-1)))end.
rewrite YkxI by(apply ApartU;lia);exact Big. }
rewrite((QdMD.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(QdMD.down_with l(strlit "j") (strlit "i")quick_round(513*quick_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000)by(unfold quick_round in*;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in*;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(Yl4P l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh&rh&g&tc&Tc&Low& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try match goal with|L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- Yl4P _ _ _ _ _=>destruct(Yl4Q r vtop tc Bv Tc Low L)as(T1&T2);do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in*;lia]]] | |- Yl4P _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in*;lia]]]end.
  all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_with l(strlit "i") (strlit "k")n 100(a+70000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_up i1).
  all:assert(Cost1':c<=a+70000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_with l(strlit "i") (strlit "k")n 100(a+140000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite((QdMD.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(up_state l(strlit "j")513 60(513*quick_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(up_state l(strlit "i")n 100(513*quick_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
Qed.
End QdXs.
Module QdXt.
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
Import QaR Qe3 QaA QbY QT QN QkX QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXr QdXs.
Definition short(vs:list(panSem.v 64)) (_:world):Prop:=YkQ8 vs<=4096.
Definition YlCC:=tracked short 51000(fun _ _ _ _=>True).
Lemma YlCD F f b r P:r<=96 ->b<=38 -> @spec_ok F f(guarded fits(fun vs=>scan_steps b r(YkQ8 vs))P) -> @spec_ok F f YlCC.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S(A&X&Y).
unfold short in A.
assert(C:scan_steps b r(YkQ8 vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt(YkQ8 vs)8 ltac:(discriminate)).
refine(N.le_trans _(38+96*(YkQ8 vs/8+YkQ8 vs mod 8))_ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S(conj _(conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted); (strlit "memcpy",YlCC);(strlit "memzero",YlCC); (strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True))].
Lemma YlCE F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(YlCD F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQC F)).
- exact(YlCD F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQE F)).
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdQF QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Import QdXt.
Definition YlCF(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word un);panSem.Val(Word vn)]=> (0<w2n n/\ w2n n<=512/\ w2n m<=512) /\YjI w v(w2n n-1)=t/\ (forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\ (forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
Definition fast_price:=quick_long+130000.
Theorem YlCG F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlCF vs w t)fast_price(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(fast_table t)40 _ _ _ _ _(YlCE F t Tp Tl)QdJe.YkX4 eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMD.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdMD.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdMD.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdMD.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdMD.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdMD.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdMD.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMD.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
unfold guestFn_bn_mod,fast_table,YlCC;cbn[Yh body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|exact I]].
lwalk;try(settle Hx Hr).
- exact Mx.
- apply Yt2 in H1;cbn[word_cmp]in H1;rewrite Yqv in H1;apply N.ltb_lt in H1.
change(w2n(w0*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply Yt2 in H1;cbn[word_cmp]in H1;rewrite Yqv in H1;apply N.ltb_lt in H1.
change(w2n((n-w0)*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n(n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply YAo in H1;cbn[word_cmp]in H1;rewrite Yqv in H1;apply N.ltb_ge in H1.
destruct H0 as(-> &j&E&Le&_);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QdXu.
Module QdXv.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Definition rooms(a:word 64)H(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word q);panSem.Val(Word r);_;panSem.Val(Word m);_;panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>QbGE.Ylt a H q(8*w2n m) /\ QbGE.Ylt a H r(8*w2n n) /\ QbGE.Ylt a H un(8*w2n m+8) /\ QbGE.Ylt a H vn(8*w2n n) |_=>False end.
Theorem YlCH F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 -> @spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh((Few&Space)&Hx&Hr)res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx(fun v _ j=>j<=quick_long)M W L Sh(conj Few(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QdMD.big_decl as B;unfold Yj1 in B;rewrite B in D;injection D as<- <- <-.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMD.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdMD.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdMD.next_word _ _ S2)as(src&v3& -> &S3);destruct(QdMD.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdMD.next_word _ _ S4)as(divisor&v5& -> &S5);destruct(QdMD.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdMD.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMD.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx)&_);destruct Space as(Q&R&U&V).
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbGq.YfcA s u a _ H(proj1 M)Hd _ E).
refine(QbGr.YfcB a s H(ValWord q) (ValWord r)m n(ValWord un) (ValWord vn) (proj1 M)Hd _ _ _ _ _ _ NM ltac:(lia)_ _ _ _ _).
all:try(rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as<-;assumption.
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
Import QaR Qe3 QU QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Import QdXt.
Definition YlCI a H:=tracked(fun vs w=>short vs w/\ match vs with panSem.Val(Word p)::_=>QbGE.Ylt a H p(YkQ8 vs)|_=>False end)51000(fun _ w _ w'=>wm w' a=wm w a).
Lemma YlCJ F a H:H<dimword 64 ->@spec_ok F(strlit "memcpy") (YlCI a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlCD F _ 38 96 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkQC F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbz.Yawr _ _ _ _ D)as Ch.
pose proof QdJe.copy_decl as B;unfold Yj1 in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbGE.Ylt a H dst(w2n len))in Space;unfold QbGE.Ylt in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(Qbz.YhB _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Q6s.YdMP s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma YlCK F a H:H<dimword 64 ->@spec_ok F(strlit "memzero") (YlCI a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlCD F _ 36 65 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkQE F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbz.Yawr _ _ _ _ D)as Ch.
pose proof QdJe.clear_decl as B;unfold Yj1 in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbGE.Ylt a H dst(w2n len))in Space;unfold QbGE.Ylt in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(Qbz.YhB _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Qad1.YdA4 s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXr QdXs.
Import QdXu QdXv QdXw.
Definition YlCL t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted); (strlit "memcpy",YlCI a H);(strlit "memzero",YlCI a H); (strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a))].
Lemma YlCM F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->@specs_ok F(YlCL t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(YlCJ F a H Hd)|apply specs_cons;[exact(YlCK F a H Hd)|apply specs_cons;[exact(YlCH F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition YlCN a H(vs:list(panSem.v 64)):=match vs with[u;m;v;n;r;q;un;vn]=>rooms a H[q;r;u;m;v;n;un;vn]|_=>False end.
Theorem YlCO F t a cap:0<w2n t ->w2n t<2^32 ->cap<dimword 64 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlCF vs w t/\ YlCN a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F(YlCL t a cap)40 _ _ _ _ _(YlCM F t a cap Tp Tl Hd)QdJe.YkX4 eq_refl).
intros vs w kx kr Sh((Few&Space)&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdMD.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdMD.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdMD.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdMD.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdMD.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdMD.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdMD.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdMD.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
destruct Space as(Q&R&U&V).
unfold guestFn_bn_mod,YlCL,YlCI;cbn[Yh body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|congruence]].
lwalk;try(settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as(-> &j&E&Le&_);injection E as ->.
all:try(settle_frame Hx Hr).
1-4:apply Yt2 in H1;cbn[word_cmp]in H1;rewrite Yqv in H1;apply N.ltb_lt in H1;rewrite small_word in H1 by(unfold wrap;lia);assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8)by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8)by(rewrite<-(n2w_w2n(n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in*;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QbGE.Ylt a cap r(w2n(n2w j*n2w 8:word 64)%w));unfold QbGE.Ylt in*;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QbGE.Ylt a cap(r+n2w j*n2w 8)%w(w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QbGE.Ylt in*;rewrite sum_value;unfold wrap in*;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply YAo in H1;cbn[word_cmp]in H1;rewrite Yqv in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QbGE.Ylt in*;intuition lia.
Qed.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdQF QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Local Transparent Yi guestAst.
Lemma YlCP:Yj1(strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (Yh guestFn_bn_mul)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mul_inputs x(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256/\w2n nb<=256/\ (forall i,i<w2n na+w2n nb ->cell dst i<>x) |_=>False end.
Definition YlCQ x w E n step cap(l:env) (u:world)k:Prop:=up_state E(strlit "i")n step cap l u k/\wm u x=wm w x.
Definition YlCR x w E n step cap(l:env) (u:world)k:Prop:=up_with E(strlit "j") (strlit "carry")n step cap l u k/\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p(i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma YlCS x w p c:p<>x ->wm(stored w p c)x=wm w x.
Proof. unfold stored;cbn[wm];destruct(decide _);congruence. Qed.
Definition YlCT:N:=5300000.
Theorem YlCU F x:@spec_ok F(strlit "bn_mul") (tracked(mul_inputs x)YlCT(fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlCP eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A&B&Away).
rewrite<-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na)in*;set(n:=w2n nb)in*;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[Yh body];unfold YlCT in*.
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(YlCQ x w l(m+n)70 40000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k((i&Le& -> &Pay) &Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
+rewrite YlCS;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(YlCQ x w l m 20000 5200000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k((i&Le& -> &Pay)&Same);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(YlCR x w l n 70(k+19000)))end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h((j&cr&Lj& -> &P)&S);rename G into Less;iterate X.
*apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlCS;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
*lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlCS;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
+lwalk;spend X;apply R;[unfold after in*;lia|exact Same].
Qed.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 Qi8 QDW QEM QdQF QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Import QdXu QdXx QdXy.
Definition YlCV:spec:=fun vs w kx kr=>exists a,tracked(mul_inputs a)YlCT(fun _ w _ u=>wm u a=wm w a)vs w kx kr.
Definition YlCW cap:spec:=fun vs w kx kr=>exists t a,0<w2n t/\ w2n t<2^32/\ tracked(fun vs w=>YlCF vs w t/\ YlCN a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)vs w kx kr.
Definition YlCX H:specs:=[(strlit "bn_mul",YlCV);(strlit "bn_mod",YlCW H)].
Lemma YlCY F H:H<dimword 64 ->@specs_ok F(YlCX H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlCU F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh(t&a&Lo&Hi&Spec);exact(YlCO F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of(p:prog 64):list(prog 64):=match p with|While _ _=>[p]|Seq a b|If _ a b=>List.app(loops_of a) (loops_of b) |Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[]end.
Definition bit_loop:=List.hd panLang.Skip(loops_of(Yh guestFn_modexp)).
Section Bits.
Variables(vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition YlCZ i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md(w2n n-1).
Definition args:=[ValWord prod;ValWord(n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition YlCa bound(l:env) (w:world)k:Prop:=exists i,i<=8192/\l=YlCZ i/\Ygo w x=t/\k+186000000*i<=bound.
Lemma YlCb w j k d tail(kx:N->Prop)kb kn kr:0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->YlCF args w t ->YlCN x cap args ->j<=8192 -> (forall a,a<=k+186000000*j+100 ->kx a) -> (forall u a,Ygo u x=t ->a<=k+186000000*j+100 ->kn(YlCZ 0)u a) ->goes(List.app(YlCX cap)tail) (Datatypes.S d)bit_loop(YlCZ j)w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes&Top&A&B).
change(Ygo w x=t)in Top.
unfold bit_loop;cbn[Yh guestFn_modexp body loops_of List.app List.hd YlCX].
apply(Ye0(YlCa(k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a(i&Li& -> &U&Pay).
unfold YlCZ;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite QdKT.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first[progress lwalk|match goal with| |- YlCV _ _ _ _=>exists x| |- YlCW _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]end];try solve[apply X;unfold after,fast_price,quick_long,quick_round,YlCT in*;lia].
all:try exact Rooms.
all:try solve[exact(conj Np(conj Np Dis))].
Ltac reload x U:=unfold Ygo;repeat match goal with H:wm ?a x=wm ?b x|- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes(conj _(conj A B)));match goal with|- YjI ?u _ _=_=>change(Ygo u x=t)end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,fast_price,quick_long,quick_round,YlCT in*;lia]]].
- rewrite QdKT.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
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
Import QaR Qe3 QU QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qad QoU.
Local Transparent Yi guestAst.
Lemma reserve_decl:Yj1(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition heap_at w p:=wg w(strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition YlCc(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p q,v=ValWord p/\heap_at w p/\heap_at u q/\w2n p+w2n n<=w2n q/\wm u=wm w|_=>False end.
Definition YlCd:=tracked(fun _ w=>exists p,heap_at w p)100 YlCc.
Lemma YlCe F:@spec_ok F(strlit "alloc")YlCd.
Proof.
intros ps body sh D s w vs kx kr M W L Sh((ptr&Ptr&Bound)&Hx&Hr)r t k E Nt K.
pose proof(YPY F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold Yj1 in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdU s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|apply Hr;[exact Le|]].
exists p,(Yac p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent Yi guestAst.
Lemma mark_decl:Yj1(strlit "heap_mark") [] (Yh guestFn_heap_mark)One.
Proof. vm_compute;reflexivity. Qed.
Lemma YlCf:Yj1(strlit "max") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_max)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mark_result:=tracked(fun _ _=>True)5(fun _ w _ u=>u=w).
Lemma Yl9G F:@spec_ok F(strlit "heap_mark")mark_result.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh(_&X&R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn[Yh body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64)u:Prop:=match vs with[panSem.Val(Word a);panSem.Val(Word b)]=>u=w/\exists z,v=ValWord z/\w2n z=N.max(w2n a)(w2n b) |_=>False end.
Definition YlCg:=tracked(fun _ _=>True)20 maximum.
Lemma max_ok F:@spec_ok F(strlit "max")YlCg.
Proof.
apply(body_ok F[]10 _ _ _ _ _ specs_nil YlCf eq_refl).
intros vs w kx kr Sh(_&X&R).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn[Yh body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yt2 in H;cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_lt in H;lia|H:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAo in H;cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_ge in H;lia end.
Qed.
End QdY0.
Module QdY1.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF.
Import QdJK QsF QdIn Qfc.
Open Scope N_scope.
Import Qa5U QdJL Qii.
Local Opaque evaluate source_work.
  Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left(take trial_text)planbit(YLE,[]).
Import Qbf QDW.
Local Transparent Yi guestAst.
Lemma Yc0L:arithmetic_read_only(arithmetic_reader 2) (Yh guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlCh:Yj1(strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (Yh guestFn_be_top_bit)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlCi:rng:=(18446744073709551615,8191).
Lemma YlCj:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,YlCi)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F(strlit "be_top_bit") [top;(0,1024)] (112651,YlCi).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarW F)|constructor]. }
destruct G as(_&Rows);rewrite YlCj in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked(fun vs _=>List.Forall2 ranged[top;(0,1024)]vs)112651(fun _ w v u=>ranged YlCi v/\u=w).
Lemma YlCk F:@spec_ok F(strlit "be_top_bit")exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh(A&X&R)r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le&Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof YlCh as T;unfold Yj1 in T;rewrite T in D;injection D as<- <- <-.
pose proof(YdA _(@Yb2 F 2)_ Yc0L s u _(proj1 M)E)as P.
unfold Qaj.Yx in P;injection P as U G;unfold YNT;rewrite U,G;exact W.
Qed.
End QdY1.
Module QdY2.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 Qi8 QDW QEM QdQF QdQI QdQW QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs QdXy.
Lemma shr2 a(z:word 64):wordLang.word_sh ast.Lsr a(w2n(n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z)in E;injection E as<-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset(k:word 64):w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite<-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join(a k y:word 64) (b:word 8):w2n a<2^32 ->wordLang.word_sh ast.Lsl(w2w b:word 64) (w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->w2n(word_or a(word_or y(n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply YkQt in S;[subst y|lia].
pose proof(QdIn.YkNW b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl(w2w b:word 64)j)<2^32).
{ intros j J;rewrite Yky1 by(unfold radix32;change(2^32)with 4294967296 in*;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate)J)as P.
change(2^24)with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4J;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4J;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition YlCl w d n:=forall j,j<n ->w2n(YjI w d j)<2^32.
Lemma YlCm w d n i y:i<n ->n<=256 ->YlCl w d n ->w2n y<2^32 ->YlCl(stored w(cell d i)y)d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlCA;exact Y|].
rewrite YkxI by(apply YlCB;lia);apply S;exact J.
Qed.
End QdY2.
Module QdY3.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdQF QdQI QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs QdXy.
Import QdY2.
Local Transparent Yi guestAst.
Lemma from_decl:Yj1(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in YlCl u d m/\same_away d m w u/\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\ YlCl u d(if first then i else n) /\same_away d n w u/\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlCS by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlCl w d i ->YlCl(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlCA;reflexivity|].
rewrite YkxI by(apply YlCB;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAo in G;cbn[word_cmp]in G;rewrite Yqv,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlCm;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdY3.
Module QdY4.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXr QdXs.
Import QdXt.
Import QdXu QdXw QdXx QdXy.
Import QdXz QdY0 QdY1 QdY3 QoU.
Local Transparent Yi guestAst.
Lemma YlCn:Yj1(strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (Yh guestFn_bn_to_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition encode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma YlCo F:@spec_ok F(strlit "bn_to_be") (tracked encode_args 160000(fun _ _ _ _=>True)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlCn eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_state l(strlit "i")n 120 150000))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlCI a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlCg); (strlit "alloc",YlCd);(strlit "bn_from_be",tracked decode_args 160000 decoded); (strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent); (strlit "memcpy",copy_choice);(strlit "memzero",YlCC); (strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Yfq 100)].
Definition mod_specs:=List.app(YlCX 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlCX List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlCY F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlCV eq_refl). }
{ exact(YlCY F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlCW 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl9G.
- apply max_ok.
- apply YlCe.
- apply from_spec.
- apply QdXr.count_spec.
- apply YlCk.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlCJ F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlCD F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQE F)).
- apply YlCo.
- apply YhwU.
- apply specs_nil.
Qed.
End QdY4.
Module QdY5.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QEM QdQF QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Import QdXu QdXv QdXx QdXy.
Import QdXz QdY3 QoU.
Import QdY4.
Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlCp p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables(vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=0<w2n n/\ w2n n<=w2n nmd/\ w2n nmd<=256/\w2n nbd<=256/\ w2n big=N.max(w2n nbd) (2*w2n n) /\ w2n md+8*w2n nmd+8<=w2n bd/\ w2n bd+8*w2n big+8<=w2n base/\ w2n base+8*w2n n<=w2n r/\ w2n r+8*w2n n<=w2n prod/\ w2n prod+16*w2n n<=w2n q/\ w2n q+8*w2n big+8<=w2n un/\ w2n un+8*w2n big+16<=w2n vn/\ w2n vn+8*w2n n<=2952790016.
Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as(N1&N2&N3&N4&N5&D1&D2&D3&D4&D5&D6&D7&D8).
Lemma YlCq:w2n(cell md(w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma YlCr i:i<w2n n+w2n n ->cell prod i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlCp;lia. Qed.
Lemma YlCs i:i<w2n nbd ->cell bd i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlCp;lia. Qed.
Lemma YlCt:QbGE.Ylt(cell md(w2n n-1))2952790016 r(8*w2n n).
Proof. pose proof YlCq;layout;unfold QbGE.Ylt;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma YlCu p m dst w t:w2n m<=w2n big ->Ygo w(cell md(w2n n-1))=t ->YlCF(reduce_args p m dst)w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply YlCp;lia.
- intros i I;intro E;symmetry in E;refine(YlCp un vn i(w2n n-1)_ _ E);lia.
Qed.
Lemma YlCv p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->YlCN(cell md(w2n n-1))2952790016(reduce_args p m dst).
Proof.
pose proof YlCq;layout;intros;cbn[YlCN reduce_args rooms];unfold QbGE.Ylt;repeat split;try right;lia.
Qed.
End Layout.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Import QdXu QdXx QdXy.
Import QdXz QdY3 QoU.
Import QdY4.
Import QdY5 QdY2.
Definition cursor w:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>w2n p|_=>0 end.
Lemma YlCw b(v:word 64):w2n b<=1024 ->wordLang.word_sh ast.Lsr(b+n2w 3)%w(w2n(n2w 2:word 64))=Some v ->w2n v=(w2n b+3)/4/\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma YlCx(n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma YlCy(n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma plus_eight(n:word 64)i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,YlCy,?small_word;unfold wrap;try lia;rewrite ?YlCy,?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlCz d n w m:YlCl w d m ->0<n ->n<=m ->YjI w d(n-1)<>n2w 0 ->0<w2n(YjI w d(n-1)) /\w2n(YjI w d(n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec(w2n(YjI w d(n-1)))0)as[E|];[exfalso;apply C;rewrite<-E,n2w_w2n;reflexivity|lia].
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdQF QdQI QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs QdXy.
Import QdY2 QdTm.
Local Transparent Yi guestAst.
Lemma from_decl:Yj1(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in YlCl u d m/\same_away d m w u/\wg u=wg w/\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\ YlCl u d(if first then i else n) /\same_away d n w u/\wg u=wg w/\ (0<(if first then i else n) ->ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlCS by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlCl w d i ->YlCl(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlCA;reflexivity|].
rewrite YkxI by(apply YlCB;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals&First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0)as[->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAo in G;cbn[word_cmp]in G;rewrite Yqv,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg&Ok);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlCm;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdY7.
Module QdY8.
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
Import QaR Qe3 QU QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qad QoU.
Local Transparent Yi guestAst.
Lemma reserve_decl:Yj1(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Import QdY0 QdY6.
Lemma YlD0 p b:ordinaryDomain p ->w2n b<=4096 ->w2n p+w2n b<=w2n(Yac p b).
Proof.
intros O B;destruct(YhvM p O)as[_ A];unfold Yco in A.
unfold Yac;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n b+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n b+7))8 ltac:(discriminate));lia.
Qed.
Definition YlD1(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p,v=ValWord p/\cursor w=w2n p/\cursor u<=2952790016/\wm u=wm w/\ (cursor w<=2952790016 \/ordinaryDomain p/\ w2n n<=4096 ->w2n p+w2n n<=cursor u) |_=>False end.
Definition YlD2:=tracked(fun _ _=>True)100 YlD1.
Lemma YlD3 F:@spec_ok F(strlit "alloc")YlD2.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&Hx&Hr)r t k E Nt K.
pose proof(YPY F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold Yj1 in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdU s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn[wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn[fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(YlD0 p n O Bn)].
Qed.
Lemma YlD4 p u v bytes:YlD1[ValWord bytes]u(ValWord p)v ->cursor u=w2n p/\ (cursor u<=2952790016 \/ordinaryDomain p/\ w2n bytes<=4096 ->w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016/\wm v=wm u.
Proof. intros(q&E&U&C&M&B);injection E as<-;auto. Qed.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXr QdXs.
Import QdXt.
Import QdXu QdXw QdXx QdXy.
Import QdXz QdY0 QdY1 QdY3 QoU QdY4 QdY7 QdY8.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlCI a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlCg); (strlit "alloc",YlD2);(strlit "bn_from_be",tracked decode_args 160000 decoded); (strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent); (strlit "memcpy",copy_choice);(strlit "memzero",YlCC); (strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Yfq 100)].
Definition mod_specs:=List.app(YlCX 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlCX List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlCY F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlCV eq_refl). }
{ exact(YlCY F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlCW 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl9G.
- apply max_ok.
- apply YlD3.
- apply from_spec.
- apply QdXr.count_spec.
- apply YlCk.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlCJ F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlCD F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQE F)).
- apply YlCo.
- apply YhwU.
- apply specs_nil.
Qed.
End QdY9.
Module QdYA.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdQF QdJC QdQZ QdTl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdXs.
Import QdXt.
Import QdXu QdXw QdXx QdXy.
Import QdXz QdY0 QdY1 QdY3 QoU.
Import QdY4 QdY5 QdY6 QdY9 QdY7 QdY8.
Local Transparent Yi guestAst.
Lemma mod_decl:Yj1(strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (Yh guestFn_modexp)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlD5(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>w2n blen<=1024/\ w2n elen<=1024/\w2n mlen<=1024|_=>False end.
Definition YlD6:N:=1530000000000.
Theorem YlD7 F:@spec_ok F(strlit "modexp") (tracked YlD5 YlD6(fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _(helpers_ok F)mod_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdMD.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdMD.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdMD.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdMD.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdMD.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdMD.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdMD.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl&El&Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,YlCg,YlD2,YlCC,exponent,YlD6 in*;cbn[Yh body List.app YlCX].
Ltac pay X R:=solve[apply X;unfold after in*;lia|apply R;[unfold after in*;lia|exact I]].
lwalk;try(pay X R).
- exact Ml.
- change(w2n w1<=512);pose proof(YlCw _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(YlCw _ _ Ml Sh)as(Me&Mlim);destruct(YlCw _ _ Bl Sh0)as(Be&Blim).
destruct H9 as(E9&maxw&Eq9&Max);injection Eq9 as<-;subst w'3.
destruct H6 as(E6&j&Eq6&J&_&Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite YlCx in Max by lia.
destruct H4 as(Sm&_&G&Ordinary);rewrite<-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_&Frame&_);rewrite<-Be in Frame.
apply YlD4 in H2;destruct H2 as(P2&L2&B2&W2).
apply YlD4 in H11;destruct H11 as(P11&L11&B11&W11).
apply YlD4 in H13;destruct H13 as(P13&L13&B13&W13).
apply YlD4 in H15;destruct H15 as(P15&L15&B15&W15).
apply YlD4 in H17;destruct H17 as(P17&L17&B17&W17).
apply YlD4 in H19;destruct H19 as(P19&L19&B19&W19).
apply YlD4 in H21;destruct H21 as(P21&L21&B21&W21).
apply YlD4 in H23;destruct H23 as(P23&L23&B23&W23).
rewrite !plus_eight in L2,L11,L19,L21 by lia.
rewrite YlCy in L13,L15,L23 by lia.
rewrite YlCy,YlCx in L17 by(rewrite ?YlCx by lia;lia).
match type of L2 with ?P ->_=>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init)end.
match type of L11 with ?P ->_=>assert(Next:P)by(left;lia);specialize(L11 Next)end.
specialize(L13(or_introl B11)).
specialize(L15(or_introl B13)).
specialize(L17(or_introl B15)).
specialize(L19(or_introl B17)).
specialize(L21(or_introl B19)).
specialize(L23(or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=YjI w'1 w2(w2n w3-1)).
assert(Good:0<w2n dig/\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(YlCz _ _ _ _ Sm N1 J(Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:Ygo w'11 addr=dig).
{ unfold Ygo;rewrite Frame by(exact(YlCs _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+exact(YlCu _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia)Top).
+exact(YlCv _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia)ltac:(lia)ltac:(lia)).
+split;intros;[apply X;unfold after,fast_price,quick_long,quick_round in*;lia|].
assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QbGE.Ylt addr 2952790016 w8(8*w2n w3))by exact(YlCt _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold fast_price,quick_long,quick_round in H2.
lwalk;try(pay X R).
*constructor;[apply Qfc.top_all|constructor;[apply Qfc.inside_of;cbn[fst snd];lia|constructor]].
*change(w2n(w3*n2w 8)%w<=4096);rewrite YlCy by lia;lia.
*exact Ml.
*exact Ml.
*exists addr;unfold YlCI;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite YlCy by lia;lia|].
change(QbGE.Ylt addr 2952790016 w8(w2n(w3*n2w 8)%w));rewrite YlCy by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try(pay X R).
destruct H9 as(Bits&Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(Ykd w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite<-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:Ygo w'12 addr=dig)by(unfold Ygo;rewrite H15,H4;exact Top).
rewrite<-(n2w_w2n w13).
refine(YlCb w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12(w2n w13)_ 46 mod_helpers _ _ _ _(proj1 Good) (proj2 Good)Ns(YlCr _ _ _ _ _ _ _ _ _ _ _ _ A)_ _ Steps _ _).
++exact(YlCu _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 _ _ ltac:(rewrite YlCx by lia;lia)T12).
++exact(YlCv _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 ltac:(rewrite YlCx by lia;lia)ltac:(unfold arranged in A;lia)ltac:(unfold arranged in A;lia)).
++intros;pay X R.
++intros;unfold YlCZ;lwalk;try(pay X R);exact Ml.
Qed.
End QdYA.
Module QdYB.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QbQ Qa5U Qfc QdJL Qii QdJd QdJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLE YaN length_state.
Import QdJf QdME QdYA.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition YlD8:row:=(strlit "modexp",(sizes,(YlD6,top))).
Lemma YlD9 F:row_fine F YlD8.
Proof.
refine(YkX0 F(strlit "modexp")sizes YlD6 top _).
intros ps p sh D s w vs kx kr M W L Sh(A&X&R).
refine(YlD7 F ps p sh D s w vs kx kr M W L Sh(conj _(conj X(fun v u k B _=>R v u k B(top_all v))))).
pose proof mod_decl as B;unfold Yj1 in B;cbn[fst snd]in D;rewrite B in D;injection D as<- <- <-.
unfold sizes in A.
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdME.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdME.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdME.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdME.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdME.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdME.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdME.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply YkX5 in B1,E1,M1;cbn[YlD5];lia.
Qed.
Definition Y7q:state2:=List.fold_left(take trial_text) (List.firstn 11 sharp_plan) (YLE,[YlD8]).
Lemma YlDA F:good F Y7q.
Proof.
unfold Y7q;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.YarW F)|constructor;[apply YlD9|constructor]].
Qed.
End QdYB.
Module QdYC.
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
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC QdJW Qii QdJL Qa6g Qa6p QdYB QdMG.
  Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->Yw6 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YCW root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yb8 Yfe)sharp_rows.
Definition curves:rows_fun:=known YFQ YG4.
Definition digits:rows_fun:=least base_rows(known(fst Y7q) (snd Y7q)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YkkN lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n) ->Ycq lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycq lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbU:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yei(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yei(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yei(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:Yei(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:Yei(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:Yei(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:Yei(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:Yei(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:Yei(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yi1 root start Yfe Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YFQ YG4 YQ7 YSk)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Y7q).
{ exact(YlDA F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Ycq lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YeG _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YeG _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YeG _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YeG _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YeG _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YeG _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YeG _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YeG _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycq lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->YbF lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start YmG s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->YbF lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YeG _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdYC.
Module QdYD.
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
Import Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qa6g Qa6p QdMG QdYC QdXn QdXq.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body.
Lemma few_computed:Yei(walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body)few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Definition pairs_funded:Prop:=forall s,reached root start YmG s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->YbF lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _(List.Forall_cons _ _(grown_hold root start Given)) (YeG _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdYD.
Module QdYE.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG Qra QHl QIx QMD Qch QcK QxH QEF Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QCL Qa6g Qa6p Qa2j QaA3 Qfr QacZ Qbo QbE QdXn.
Local Opaque evaluate Yi guestAst.
    Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark YmG=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s YmG e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ykq pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yki name,s)=(None,t) ->False.
Proof.
unfold Yki;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yki name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yki name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yki in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZs _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Ygf _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZs _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Ygf _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match YmG with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached YmG s YmG e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct YmG eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOv s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOv s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=YmG)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdYE.
Module QdYF.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QaU QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG QHl QIx QMD Qag Qch QcK QxH QEF Qaf Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdD Qaf Qaq QJ QN.
Import QCL Qa2j QaA3 QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYE Qkp QjS QaU QacZ Qbf QdXn.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example Ykgm:forallb(YaG run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Ykgm as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOv)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yia entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdYF.
Module QdYG.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QCK Qcq Qc1 QgE Qjm Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat QcP Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah QQ Qac QyU Qai QJ Qab QBa QY QN Qdm QG Qae Qba QHl QIx QMD Qag Qch QcK QxH Qb3 QEF Qhg QAI Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdD Qaj Qaq QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYE QjS QacZ Qaj.
Local Opaque evaluate Yi guestAst.
Import QdYF QYh Qbg8 Qbg9 Q2N Q0I QdU.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yia entry ->late_run lower Yia entry ->YE entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yzn entry child cr msg ->reached Yia entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yia,entry)))).
{ destruct(evaluate(Yia,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y11 input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YE en child)by(change(YE(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhu en child(cr+n2w 103)%w).
{ apply(Yuq entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhu x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuq en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYL input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfR2 input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfw z Yia entry/\reached Yia entry prologue p/\Yl p=Yl entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yek(w2n cr)(globals entry) /\Yhu entry child(cr+n2w 103)%w/\ Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
  assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq0 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHr op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybs op m 120)Open)as Length.
destruct(Yawi op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybs op m 120)Length(Ybs op m 40)(Ybs op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybs op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Yuq x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybw op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycc z p bs tx msg fence first).
{ exact(Yfa z op p _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydh cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YJu cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeg p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgU p entry);[intros Ow;apply YhI;exact(eq_sym Ep)|exact(YgU z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YE;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdYG.
Module QdYH.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaf Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI Qbj Qah QbO Qac QyU Qai QJ Qab QBa QY Qdm QG Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qpa QmO Qld QaO Qlm Qox Qkz QjZ QuB Qsp QsO QDp QAI QMx QCL.
Import QuB Qsp QsO QDp QAI QMx QWb QdNN QbtM QbtL Qa59 QCL QzV QdYE QdYF QdYG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybm s c x ->YN c(strlit "start_child")a ->exists v,reached Ybm s message_site v/\lreach message_site v c x/\YB0 call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YFT(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yaoa)))s)in Root.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMv y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YS4 _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWG(snd Yyt))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N1)|].
destruct(Yap2 _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yyt)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmB _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YFT=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YFT Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold Quc.child_msg_site,Ybm in L;rewrite Yap0 in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSf en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh8X v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Ykly v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh8W en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaox en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->pairs_ok Yfw(Yi0 e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok Yfw z) ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yi0 e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yi0 e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yi0 e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YKR;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDD g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLH;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdYH.
Module QdYI.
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
Import Qwd QHo QJp QIp QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr QfE QcW2 QAC Qud Q1B Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QGb QLm QZ QU QcMY QfJ Qqe QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QbZ Qa5 Qao Qbr QaR QaI Qac Qsx QmG Qtz Qty Qtl QtA QiH QhE Qj1 QT Qxf QtF.
Import Qyo Qxx.
Import QdU Qat FrameIterationWork QQ QbF Qji QJ Qab QxE QtP Qgw QfL QqM QN QG.
Import Qaf Qaq QBc QcOM QBa Q4Z SiteTracker QcK QdMh QdMk QdMt Qmm Qjl.
Import QdMe QdN1 QdNL QdNM QWT QlU QGQ QGP QjZ QeN Qv1 QAG QQW QCL QacZ Qaj Qbsx Qet Qrf QCE Qkz Qbsy QaN QbI Qas Qa3 QfS Qku Qw0 QCQ QdNS.
Open Scope N_scope.
Import ListNotations.
Import Qbsy Qwd QqP QcVi QlC QKq QcYq QcYo QcYs QcYx QbtA QU2 QdNU QdNV.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->YaB s ev rec ->Yad s ev ->Y7 s ->YdH s ev ->YmI s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YIP s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybk,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->YdH s ev ->spendable s ev<=30000002 ->Yics h(Yax op)ev rec -> (forall o node a0,YN node(strlit "get_account")a0 ->Y82(YeD op)h o ev rec node(strlit "get_account")a0) ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YkmJ op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YkmL op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YkmH pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path Yb4 tgt v(Yh(Yax op))h).
{ replace Yb4 with(Ykm9 op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Yid1 s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhv i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->mapped s ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->YdH s ev ->spendable s ev<=30000002 ->Yicj h(Yax op)ev rec ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YkmJ op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YkmL op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YkmH pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path YgO(Y6t(Yh(Yax op)))x(Yh(Yax op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(YklJ d)as(Cut&N1&Free&_).
destruct(cut_state(Yl9[strlit "generic_call"])YgO ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yax(quiet_op d)))_ h c x Cut Free(YvH[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(Yf9 _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Yud(request_site(YPG(Yh(Yax op))))y(Yh(Yax op))h ->YmI s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(Yicn s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(Ykm5 start s h x op ev rec gas Op M At Fr Gap Before Start Fx)as Paid.
exists(Yhv i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QdYI.
Module QdYJ.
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
Import QHo Qb1 QJp QIp QnA Qba QhX QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr Qbj QfE QcW2 QAC Qud Qld Q1B QuH Qku QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf Qbp QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QU QcMY QfJ Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD QbZ Qa5 Qao QaG QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QBc Qqf QcOM QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qt9 Qv1 QAG QQW.
Open Scope N_scope.
Import ListNotations.
Import QZm QcZ0 QcYs Qet QfS QCQ QdYE QdYI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx ->YdH s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yid4 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiUi o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb4(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybw pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yey s h1 ev rec MG1 Ex)Before After(Yed s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y4B s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yklt input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(YklR cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yklu input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yey pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdYJ.
Module QdYK.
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
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdYE QdYH QdYJ.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(YklP s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yoa s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdYK.
Module QdYL.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QJJ QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QN2 QMD QcK QxH QEF.
Import SiteTracker Qpv Qud QA3 QDI.
Import Qas QOu Qjl.
Import QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI QbO QyU QJ Qab QBa Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa Qld Qkz QjZ QAI Qhg Qqr Qjz QCL.
Import QAI Qhg Qqr Qjz QWb QdNZ QdYH QCL QzV QdYE QdYF QdYG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhqw en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YkmO en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiO z m ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YfzB p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymy g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdYL.
Module QdYM.
Import byte.
Import QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ Qqr QWb QiY QO7 QaN Qgv Qtk QHo QGQ QfE Qqe QJp QAC QIp Qld.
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
Import QrB Qsx QmG Qtz Qty Qtl QtA Qxf QtF Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP Qao.
Import SiteTracker QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QT Qag Qch Qjd Qjt QoS Qng Qo6 QbK QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import QaF FrameIterationWork Qah QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw QfL QqM QN QG QlU Qau QwJ Qkf Qv1 QQ7 QHj QlC Qcl QkG QbZ Qkz.
Import QCL QzV.
Open Scope N_scope.
Import ListNotations.
Import QU2 QdYE QdYL QdYI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yl h=Yl s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yey x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfo h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YklJ b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qch.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywj input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydz(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymy g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdDf(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeQ input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdYM.
Module QdYN.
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
Import QrB QdU Qja QbZ Qd5 Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdYE QdYH QdYJ QaF QcYp QU2 QdYI QdYM.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->eval s Yar=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yey x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(Yicm input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdYN.
Module QdYO.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu Qjl.
Import QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QkL QLI QE8 QLA QOI QbO Qac QyU Qai QJ Qab QBa QY QG.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ QOc Qox Qkz QjZ QCL.
Import QWb QCL QzV QdYE QdYF QdYG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ QiY QfT Qlq Qbp Qav Qcj QkL QzQ QNu Qw0 QdMe QdYH QdNd.
  Local Abbreviation creation_calls:=(Yl9[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]Yc4=Some Y7f/\ excludes_site(Yl9[strlit "start_child"])(fun _=>true)(before_mark message_mark Yc4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark YmP)(functions guestAst)=true/\ forallb(YaG message_mark YjP)(functions guestAst)=true/\excludes_site message_mark YjP Ygu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbT g c x ->YN c(strlit "start_child")args ->exists m,reached YbT g Yc4 m/\lreach Yc4 m c x.
Proof.
intros L Here.
pose proof(YvH[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(YvH[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbT gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhq gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Ygfg=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Ygfg extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YbT g0 ->lower<=clock x ->lreach YbT g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Yl9[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ g c x Cut Free(YvH[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y7f in Lv.
destruct(Yf9 _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y7 v).
{ refine(Yld message_mark start v Y7f lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YkmR en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YWC in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdYO.
Module QdYP.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qao QyU QJ Qab QBa QY QN QHl QIx QMD QcK QxH QEF Qaf QjZ Qkz Qam.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdD Qaf QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYE QjS QacZ Qbf.
Local Opaque evaluate Yi guestAst.
Import QdYF QU Qam Qw0 QhM QdNS QaN Qbp.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yvw Yk5.
Definition ca_body:=match Yk5 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Yl9[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)after_msg) /\ Yk5=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yk5/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaG dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(Ygf _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YmB _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdJ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(YvH[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yk5 s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(Ykm4 _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yk5(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YmB _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybh v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFn _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(Ygf _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Ygf _ _ _ _ _ _ In Here No).
Qed.
End QdYP.
Module QdYQ.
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
Import QbfR QlR QcOX QDp Qya QcN6.
Import QDI QJO QJP QFp QdU Qb3 QT Qag Qch Qjd QbL Qbj QbO QmM QNw QNx QNm QNy QfL Qud Qae.
Import Qtk QgW QxL Qbfh QeB Qat QZ Qhg QU QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QJ Qb0 Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QBa QY QN QkG QG Qay Qas QlU Qkf Qau QcW0.
Import QbfD QbfE SiteTracker QjZ Qkz Qw0 QdMe QOc QdMu QdMv QOu QdMw QdMx QdMy QdMz QdN0 QhM Qjl QEF QcK QA3 Qpv QMD.
Open Scope N_scope.
Import ListNotations.
Import Qbg8 QdN1 QdYE QdYF QdYG QdYP.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->QJ.entry_call w(strlit "start_child")YfxB p ls rt -> (exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yio w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6E w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfR.create_args=Some vs)in A.
cbn[QbfR.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yi0 en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9B s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoA w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Ycf w s _ _ _ _ _ _(Ya3 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(YvH _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(Ygf _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgJ s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9s en0 z).
{ apply Ygfm;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgJ,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgJ Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiX z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YklF input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YklG bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YklI bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(YklH cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydh cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YJu cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya7 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yo by lia;lia.
Qed.
End TrackCache.
End QdYQ.
Module QdYR.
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
Import Qtk QZZ QgW QzQ QGb QLm QZ QcMY QfJ Qtp Qtj Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r Qkf Qau QrB QoD Qan Qa5 Qao QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QeK QN QG Qri Qas.
Import QdS Qaf QKa QBc Qda QlU QkR Qa0 Qla QcOM QkL Qyq QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMs QdMt QdN1 Qmm QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Import QbO Qv1 QdYE QdYO QdYQ Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfF d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfF d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbT)as ->.
{ rewrite(Qch.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbI _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Ykl2 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklB input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Ykky cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd3 a pre en bs tx Eq Spre))].
refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbT en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Yaa _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfxB)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdYR.
Module QdYS.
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
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QZ QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL Qls QaQ QN QG QlX Qri.
Import QlU Qau QwJ Qla QrY QdN Qkf Qv1.
Open Scope N_scope.
Import QdYE QdYR.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(YfF d)h ->Yl h=Yl s ->pairs_ok(YfF d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Ykv s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyA s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(Yoa s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdYS.
Module QdYT.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG Qra QHl QIx QMD Qch QcK QxH QEF Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QCL Qa6p Qa2j QaA3 Qfr QacZ Qbo QbE QdXn.
Local Opaque evaluate Yi guestAst.
    Definition blue_pair:=Yh guestFn_pre_bls_pairing.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ykq pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yki name,s)=(None,t) ->False.
Proof.
unfold Yki;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yki name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yki name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yki in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZs _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Ygf _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZs _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Ygf _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOv s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOv s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdYT.
Module QdYU.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QaU QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG QHl QIx QMD Qag Qch QcK QxH QEF Qaf Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdD Qaf Qaq QJ QN.
Import QCL Qa2j QaA3 QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYT Qkp QjS QaU QacZ Qbf QdXn.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example Ykgm:forallb(YaG run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Ykgm as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOv)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yia entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdYU.
Module QdYV.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QCK Qcq Qc1 QgE Qjm Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat QcP Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah QQ Qac QyU Qai QJ Qab QBa QY QN Qdm QG Qae Qba QHl QIx QMD Qag Qch QcK QxH Qb3 QEF Qhg QAI Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdD Qaj Qaq QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYT QjS QacZ Qaj.
Local Opaque evaluate Yi guestAst.
Import QdYU QYh Qbg8 Qbg9 Q2N Q0I QdU.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yia entry ->late_run lower Yia entry ->YE entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yzn entry child cr msg ->reached Yia entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yia,entry)))).
{ destruct(evaluate(Yia,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y11 input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YE en child)by(change(YE(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhu en child(cr+n2w 103)%w).
{ apply(Yuq entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhu x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuq en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYL input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfR2 input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfw z Yia entry/\reached Yia entry prologue p/\Yl p=Yl entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yek(w2n cr)(globals entry) /\Yhu entry child(cr+n2w 103)%w/\ Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
  assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq0 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHr op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybs op m 120)Open)as Length.
destruct(Yawi op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybs op m 120)Length(Ybs op m 40)(Ybs op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybs op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Yuq x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybw op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycc z p bs tx msg fence first).
{ exact(Yfa z op p _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydh cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YJu cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeg p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgU p entry);[intros Ow;apply YhI;exact(eq_sym Ep)|exact(YgU z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YE;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdYV.
Module QdYW.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaf Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI Qbj Qah QbO Qac QyU Qai QJ Qab QBa QY Qdm QG Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qpa QmO Qld QaO Qlm Qox Qkz QjZ QuB Qsp QsO QDp QAI QMx QCL.
Import QuB Qsp QsO QDp QAI QMx QWb QdNN QbtM QbtL Qa59 QCL QzV QdYT QdYU QdYV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybm s c x ->YN c(strlit "start_child")a ->exists v,reached Ybm s message_site v/\lreach message_site v c x/\YB0 call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YFT(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yaoa)))s)in Root.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMv y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YS4 _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWG(snd Yyt))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N1)|].
destruct(Yap2 _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yyt)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmB _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YFT=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YFT Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold Quc.child_msg_site,Ybm in L;rewrite Yap0 in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSf en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh8X v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Ykly v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh8W en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaox en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->pairs_ok Yfw(Yi0 e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok Yfw z) ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yi0 e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yi0 e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yi0 e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YKR;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDD g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLH;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdYW.
Module QdYX.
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
Import QHo Qb1 QJp QIp QnA Qba QhX QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr Qbj QfE QcW2 QAC Qud Qld Q1B QuH Qku QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf Qbp QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QU QcMY QfJ Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD QbZ Qa5 Qao QaG QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QBc Qqf QcOM QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qt9 Qv1 QAG QQW.
Open Scope N_scope.
Import ListNotations.
Import QZm QcZ0 QcYs Qet QfS QCQ QdYT QdYI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx ->YdH s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yid4 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiUi o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb4(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybw pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yey s h1 ev rec MG1 Ex)Before After(Yed s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y4B s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yklt input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(YklR cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yklu input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yey pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdYX.
Module QdYY.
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
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdYT QdYW QdYX.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(YklP s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yoa s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdYY.
Module QdYZ.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QJJ QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QN2 QMD QcK QxH QEF.
Import SiteTracker Qpv Qud QA3 QDI.
Import Qas QOu Qjl.
Import QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI QbO QyU QJ Qab QBa Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa Qld Qkz QjZ QAI Qhg Qqr Qjz QCL.
Import QAI Qhg Qqr Qjz QWb QdNZ QdYW QCL QzV QdYT QdYU QdYV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhqw en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YkmO en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiO z m ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YfzB p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymy g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdYZ.
Module QdYa.
Import byte.
Import QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ Qqr QWb QiY QO7 QaN Qgv Qtk QHo QGQ QfE Qqe QJp QAC QIp Qld.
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
Import QrB Qsx QmG Qtz Qty Qtl QtA Qxf QtF Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP Qao.
Import SiteTracker QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QT Qag Qch Qjd Qjt QoS Qng Qo6 QbK QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import QaF FrameIterationWork Qah QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw QfL QqM QN QG QlU Qau QwJ Qkf Qv1 QQ7 QHj QlC Qcl QkG QbZ Qkz.
Import QCL QzV.
Open Scope N_scope.
Import ListNotations.
Import QU2 QdYT QdYZ QdYI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yl h=Yl s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yey x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfo h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YklJ b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qch.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywj input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydz(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymy g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdDf(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeQ input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdYa.
Module QdYb.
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
Import QrB QdU Qja QbZ Qd5 Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdYT QdYW QdYX QaF QcYp QU2 QdYI QdYa.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->eval s Yar=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yey x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(Yicm input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdYb.
Module QdYc.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu Qjl.
Import QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QkL QLI QE8 QLA QOI QbO Qac QyU Qai QJ Qab QBa QY QG.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ QOc Qox Qkz QjZ QCL.
Import QWb QCL QzV QdYT QdYU QdYV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ QiY QfT Qlq Qbp Qav Qcj QkL QzQ QNu Qw0 QdMe QdYW QdNd.
  Local Abbreviation creation_calls:=(Yl9[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]Yc4=Some Y7f/\ excludes_site(Yl9[strlit "start_child"])(fun _=>true)(before_mark message_mark Yc4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark YmP)(functions guestAst)=true/\ forallb(YaG message_mark YjP)(functions guestAst)=true/\excludes_site message_mark YjP Ygu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbT g c x ->YN c(strlit "start_child")args ->exists m,reached YbT g Yc4 m/\lreach Yc4 m c x.
Proof.
intros L Here.
pose proof(YvH[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(YvH[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbT gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhq gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Ygfg=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Ygfg extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YbT g0 ->lower<=clock x ->lreach YbT g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Yl9[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ g c x Cut Free(YvH[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y7f in Lv.
destruct(Yf9 _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y7 v).
{ refine(Yld message_mark start v Y7f lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YkmR en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YWC in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdYc.
Module QdYd.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qao QyU QJ Qab QBa QY QN QHl QIx QMD QcK QxH QEF Qaf QjZ Qkz Qam.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdD Qaf QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYT QjS QacZ Qbf.
Local Opaque evaluate Yi guestAst.
Import QdYU QU Qam Qw0 QhM QdNS QaN Qbp.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yvw Yk5.
Definition ca_body:=match Yk5 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Yl9[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)after_msg) /\ Yk5=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yk5/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaG dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(Ygf _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YmB _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdJ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(YvH[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yk5 s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(Ykm4 _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yk5(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YmB _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybh v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFn _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(Ygf _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Ygf _ _ _ _ _ _ In Here No).
Qed.
End QdYd.
Module QdYe.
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
Import QbfR QlR QcOX QDp Qya QcN6.
Import QDI QJO QJP QFp QdU Qb3 QT Qag Qch Qjd QbL Qbj QbO QmM QNw QNx QNm QNy QfL Qud Qae.
Import Qtk QgW QxL Qbfh QeB Qat QZ Qhg QU QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QJ Qb0 Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QBa QY QN QkG QG Qay Qas QlU Qkf Qau QcW0.
Import QbfD QbfE SiteTracker QjZ Qkz Qw0 QdMe QOc QdMu QdMv QOu QdMw QdMx QdMy QdMz QdN0 QhM Qjl QEF QcK QA3 Qpv QMD.
Open Scope N_scope.
Import ListNotations.
Import Qbg8 QdN1 QdYT QdYU QdYV QdYd.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->QJ.entry_call w(strlit "start_child")YfxB p ls rt -> (exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yio w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6E w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfR.create_args=Some vs)in A.
cbn[QbfR.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yi0 en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9B s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoA w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Ycf w s _ _ _ _ _ _(Ya3 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(YvH _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(Ygf _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgJ s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9s en0 z).
{ apply Ygfm;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgJ,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgJ Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiX z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YklF input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YklG bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YklI bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(YklH cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydh cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YJu cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya7 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yo by lia;lia.
Qed.
End TrackCache.
End QdYe.
Module QdYf.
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
Import Qtk QZZ QgW QzQ QGb QLm QZ QcMY QfJ Qtp Qtj Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r Qkf Qau QrB QoD Qan Qa5 Qao QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QeK QN QG Qri Qas.
Import QdS Qaf QKa QBc Qda QlU QkR Qa0 Qla QcOM QkL Qyq QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMs QdMt QdN1 Qmm QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Import QbO Qv1 QdYT QdYc QdYe Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfF d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfF d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbT)as ->.
{ rewrite(Qch.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbI _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Ykl2 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklB input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Ykky cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd3 a pre en bs tx Eq Spre))].
refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbT en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Yaa _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfxB)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdYf.
Module QdYg.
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
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QZ QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL Qls QaQ QN QG QlX Qri.
Import QlU Qau QwJ Qla QrY QdN Qkf Qv1.
Open Scope N_scope.
Import QdYT QdYf.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(YfF d)h ->Yl h=Yl s ->pairs_ok(YfF d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Ykv s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyA s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(Yoa s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdYg.
Module QdYh.
Import Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 QeD Qbr QT QoM Qpn QpN QsI QjP Qjg.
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
Import Qgp QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QaF QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QeD.
Import QZ QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab QY Qoj QqA QQ QN Qht QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK Qmm QcN QcO QQ Qhq.
Import QaF FrameIterationWork Qor.
Import Qxc Qyd Qxl QwW.
Open Scope N_scope.
Import Qx6 Qjl.
Import QeD Qet QfS Qa3 QfE QwW Qxl Qor SiteTracker QCL QhM QU2 Qv0 IRBackCapBuilderShift Qri.
Import QdYC QdYT QdN3 QdN4 QdYY QdYb QdYg QdXn.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yli x ->Yl s=Yl x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YE in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YklM x ev credit Act Pot)as Low.
split;[apply(YsB x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybk,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ Yos YklN))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ Yos YklN))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfF d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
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
  Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_bls_pairing"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(YtM(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YtI start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Yhh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YoH(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Yhh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YklL f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->forall e,reached YR s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YWA 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YxH 3 _ _ _ _ At)(YCv 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YxH 3 _ _ _ _ He))as V.
exact V.
Qed.
End QdYh.
Module QdYi.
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
Import QaR Qe3 QU QaA QbY Qap QT QN QmU QaO QJ Qbe QdW QhL Qfc Qo8 QbQ QoO QJs QHK Qii QJi QcZ Qbu QQ QnQ Qf5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QcJJ.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with|Cmp asm.Less(Var Local i) (Var Local n)=>if(framed n p&& (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half))then match framed_stride i p,price p with|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YF(While e p)+(YF(While e p)+b)*hi)|_,_=>None end else None|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Yb9 F YF p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)-> (forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less(Var Local i) (Var Local n)in forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While e p)s=Some k ->k<=YF(While e p)+(YF(While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-Yu0 w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with(m:=YF(While e p)+(YF(While e p)+b)*rank s);[|unfold rank;nia].
refine(YnU YF e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u(Map&Sn&Iw& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true)by exact Lt.
rewrite(YhwH w upper(Iw w Wd)ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(Yas1 _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Yw3 w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YI _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybf _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold Ya in Next;rewrite Next in V;injection V as<-;lia|].
unfold rank;rewrite(Yw3 w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Yb9 F YF q k) ->count_quote price l e p=Some c ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _(proj2(flat_inside _ _(range_sound s l K(Var Local i)(ValWord w)Wd)))I).
- pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.
  Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkUQ L m T n)n b[]))l e q) (YkUQ L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Ydp F(YaN m) ->List.Forall(row_fine F)T ->YkUd(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkUS F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkUQ L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkUQ L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
  Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a|Some o=>match YaN(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydp F(YaN(fst a|+ (strlit f,rc o)))).
{ refine(YlN(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaN(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
End Sound.
End QdYi.
Module QdYj.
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
Import QaR Qe3 QaA QbY QT QN QJ QdW Qfc Qo8 QJs QHK Qii QJi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1c Qa1d.
Import lemmas.
Import Qa1y QjF.
Import SourceSemantics.
Import QN Qf5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdQA.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition YlDB(n:N) (x:word 64):Prop:=w2n x<=n \/W<=w2n x+n.
Lemma YlDC(x:word 64):YlDB W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma YlDD n m x y:YlDB n x ->YlDB m y ->YlDB(n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold YlDB;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with W in*.
destruct(N.lt_ge_cases(w2n x+w2n y)W).
- rewrite N.mod_small by lia;lia.
- replace(w2n x+w2n y)with((w2n x+w2n y-W)+1*W)by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma YlDE n m x y:YlDB n x ->YlDB m y ->YlDB(n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt(x-y)%w);change(dimword 64)with W in*;pose proof(Ykwg x y);unfold YlDB;lia.
Qed.
Lemma YlDF(x:word 64):YlDB B(word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma YlDG(x:word 64):YlDB B(word_asr x 32).
Proof. unfold YlDB;rewrite Ykwf;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma YlDH(x:word 64):YlDB B(word_and x(n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma YlDI(x:word 64):YlDB(32*B)x ->w2n(word_asr x 32)<33 \/W-33<=w2n(word_asr x 32).
Proof.
unfold YlDB;rewrite Ykwf;destruct(N.leb_spec 9223372036854775808(w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in*;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QdYj.
Module QdYk.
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
Import ast.
Import QdYj.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->YlDB(L x)w.
Definition pair_bound(b:binop) (y:exp 64)n m:N:=match b with|Add|Sub=>n+m|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end|_=>W end.
Definition YlDJ(b:shift) (y:exp 64):N:=match b,y with|Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W|_,_=>W end.
Fixpoint radius(L:lens) (e:exp 64):N:=match e with|Const w=>w2n w|Var Local x=>L x|Op b[x;y]=>pair_bound b y(radius L x) (radius L y) |Op Add[a;b;c]=>radius L a+(radius L b+radius L c) |Op Add[a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e))) |panLang.Shift b _ y=>YlDJ b y|_=>W end.
Lemma YlDK(w:word 64)n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros<-;symmetry;apply n2w_w2n. Qed.
Lemma YlDL {F}(s:state 64 F)L(S:sized s L):forall e w,eval s e=Some(ValWord w)->YlDB(radius L e)w.
Proof.
fix IH 1;intros e w;destruct e as[w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn[radius];try solve[intros;apply YlDC].
- cbn[eval];intros[= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply YlDC].
- destruct l as[|x[|y[|z zs]]].
1,2:destruct b;intros;apply YlDC.
2:{ destruct zs as[|u[|v[|h hs]]];destruct b;try solve[intros;apply YlDC].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlDD _ _ _ _(IH x a X)(YlDD _ _ _ _(IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlDD _ _ _ _(IH x a X)(YlDD _ _ _ _(IH y b Y)(YlDD _ _ _ _(IH z c Z)(YlDD _ _ _ _(IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[pair_bound];try solve[intros;apply YlDC].
+intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-;exact(YlDD _ _ _ _(IH x a X)(IH y d Y)).
+intros[= <-];exact(YlDE _ _ _ _(IH x a X)(IH y d Y)).
+destruct y;try solve[intros;apply YlDC].
cbn[eval]in Y;injection Y as ->;destruct(w2n d=?4294967295)eqn:D;[|intros;apply YlDC].
apply YlDK in D;subst d;intros[= <-];exact(YlDH a).
- destruct s0;destruct e2 as[w0| | | | | | | | | | | | | | | ];cbn[YlDJ];try solve[intros;apply YlDC].
all:cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply YlDC];destruct(w2n w0=?32)eqn:D;try solve[intros;apply YlDC];apply YlDK in D;subst w0;intros[= <-];first[exact(YlDF a)|exact(YlDG a)].
Qed.
End QdYk.
Module QdYl.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ QJ Qbe QdW Qfc Qo8 QJs QHK Qii QJi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1c Qa1d.
Import lemmas.
Import Qa1y QjF.
Import SourceSemantics.
Import QN Qa2s Qf5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYj QdYk Qmz.
Local Abbreviation W64:= (18446744073709551616%N).
Definition update(L:lens)x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma YlDM {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized(set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros[= ->];exact(YlDL s L S e w E)|apply S].
Qed.
Fixpoint sweep depth(L:lens)(p:prog 64):option lens:=match depth with|O=>Some L|S d=>match p with|Dec x _ e q|Seq(Assign Local x e)q=>sweep d(update L x e)q|_=>None end end.
Definition col:=strlit "col".
Definition YlDN d:=match sweep(Nat.pred(YaWd(Yh d)))unknown(Yh d)with|Some L=>L col|None=>W64 end.
Example cols_ok:(YlDN guestFn_p256_fp_mul<=?32*4294967296)&&(YlDN guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlDO {F} c: @Ydp F c ->forall depth p n L R,prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m, (forall s:state 64 F,mapped s->sized s R->Qb5.Ybr s(suffix_at depth p)m)->forall s:state 64 F,mapped s->sized s L->Qb5.Ybr s p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as<-;injection U as<-;exact(tail st M S0). }
destruct p;cbn[sweep]in U;try discriminate U;cbn[prefix_price]in Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as<-.
intros r t k E ok W.
eapply N.le_trans;[apply(YpU m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail(set_var m0 v st)M(YlDM st L m0 e v S0 V)o u h).
- destruct(Ydr c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:J;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as<-.
intros r t k E good W.
rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[z|]u]eqn:D;rewrite<-?YaW in W;destruct(YaD YF p1 st)as[j Y];rewrite Y in W.
+injection E as<- <-;pose proof(YeF c env _ _ A st _ _ _ M D good Y);injection W as<-;change(1+j<=1+(a+b)+m);lia.
+destruct(YaD YF p2 u)as[h H];rewrite H in W.
pose proof(YeF c env _ _ A st _ _ _ M D ltac:(discriminate)Y)as LJ.
pose proof(YI _ _ _ _ D M)as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_|Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as<-.
pose proof(IH p2 b _ _ J U m tail _ Mu(YlDM st L _ _ _ S0 V)_ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b)+m);lia.
Qed.
End QdYl.
Module QdYm.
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
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ Qbu QJ Qbe QdW Qfc Qo8 QJs QHK Qii QJi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26.
Import lemmas.
Import Qa1y Qa26 QjF Qfu QU.
Import SourceSemantics.
Import QN Qa5G Qa5J Qbu Qa2s Qf5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdJg QdYj QdYk Qq5.
Local Abbreviation W64:= (18446744073709551616%N).
Import QdYl.
Definition low_carry(w:word 64):Prop:=w2n w<33.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Yb9 F YF(YG2 true)p1 ->@Yb9 F YF(YG2 false)p2 ->@Yb9 F YF rest p3 ->mapped s ->YiS s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->let L1:=While(YZh true) (YG2 true)in let L2:=While(YZh false) (YG2 false)in let q:=Seq L1(Seq L2 rest)in forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YF q s=Some k ->k<=2+(YF L1+(YF L1+p1)*carry_rounds)+(YF L2+(YF L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YF L1 s=Some j ->j<=YF L1+(YF L1+p1)*carry_rounds/\ (r1=None ->mapped u/\exists a' b' c' d' w',YiS u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(YkXD s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y7a true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y7a true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y7a,carry_rounds,YaQB;destruct(_<? _);lia).
split;[pose proof(YkXC true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(YkXF true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(YkXD u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y7a,debt in Le;change radix with(2^64)in Le;unfold YaQB in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite YaW in W1;cbn[work_layer]in W1;unfold Yan in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?YaW in W;destruct(YaD YF L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaD YF(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite YaW in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YF L2+(YF L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(Qq5.YGP L2 rest(YF L2+(YF L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y7a false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y7a false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y7a,carry_rounds,YaQC;destruct(_<? _);lia).
pose proof(YkXC false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(YF(While(YZh true) (YG2 true))+(YF(While(YZh true) (YG2 true))+p1)*carry_rounds)
+(YF(While(YZh false) (YG2 false))+(YF(While(YZh false) (YG2 false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Yb9 F YF(YG2 true)p1 ->@Yb9 F YF(YG2 false)p2 ->@Yb9 F YF rest p3 ->forall(s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->YlDB(32*4294967296)w)->Qb5.Ybr s(YkXG es rest) (YkXH es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold YkXG in E,W;set(q:=Seq(While(YZh true) (YG2 true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yhr(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YF A s=Some x/\x=YF A)by(destruct(YaD YF A s)as[x X];exists x;split;[exact X|];rewrite YaW in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite YaW in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaD YF D u)as[d Hd];assert(Kj:k=1+(YF A+d)).
{ pose proof Hd as Hd';rewrite YaW in Hd';rewrite X' in W;assert(Ww:YiW(YF(Seq A D)) (Yog(Some(YF A)) (work_layer YF(source_work YF)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YF D+loops_cost p1 p2 p3);[|change(YkXH es rest)with(1+YF A+YF D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply Qfc.paid_eq in Hd;change(YF(Dec r_key Yhr(panLang.RStruct es)q))with(YF D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yhr=shape_of v))eqn:Sv;[|injection E as<- <-;apply Qfc.paid_eq in Hd;change(YF(Dec r_key Yhr(panLang.RStruct es)q))with(YF D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(Qh9.YFA v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,Qfu.quad a b c d0))u)with(set_var r_key(Qfu.quad a b c d0)u)in E,Hd;destruct(evaluate(q,set_var r_key(Qfu.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaD YF q(set_var r_key(Qfu.quad a b c d0)u))as[h Hh].
assert(Kh:d=YF D+h)by(pose proof Hh as Hh';rewrite YaW in Hh';rewrite Hh' in Hd;apply Qfc.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(YlDI w(Cols w Col))o z h Eq Nt Hh).
- exact Mu.
- unfold YiS;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(YiW(YF(Seq A D)) (Some(YF A))=Some k)in W;change(YkXH es rest)with(1+YF A+YF D);assert(Kk:k=1+YF A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWd(Yh d))) (Yh d),Ydr c(YG2 true),Ydr c(YG2 false),Ydr c(YkXK d)with|Some a,Some p1,Some p2,Some p3=>Some(a+(YkXH(YkXJ d) (YkXK d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Ydp F c ->YkXI d=YkXG(YkXJ d) (YkXK d) ->YlDN d<=32*4294967296->carry_quote c d=Some n ->@Yb9 F YF(Yh d)n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(Ydr c(YG2 true))as[p1|]eqn:Q1;[|discriminate];destruct(Ydr c(YG2 false))as[p2|]eqn:Q2;[|discriminate];destruct(Ydr c(YkXK d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
unfold YlDN in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(YlDO c Env _ _ _ _ _ A U _ _ s M(fun x w H=>YlDC w)r t k).
change(suffix_at(Nat.pred(YaWd(Yh d))) (Yh d))with(YkXI d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3(@YeF F c Env _ _ Q1) (@YeF F c Env _ _ Q2) (@YeF F c Env _ _ Q3)st Ms).
intros w H;pose proof(S col w H);unfold YlDB in*;lia.
Qed.
End QdYm.
Module QdYn.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbQ QdW Qfc Qxb Qii Qf5 QnI Qmy.
Open Scope N_scope.
Import Qa5K QdJg Qln QdYl QdYm.
Definition YlDP d:=match QdYm.carry_quote(YaN YaqH)d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in YlDP guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in YlDP guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::YkXv.
Lemma YlDQ F:List.Forall(@YPC F)repriced.
Proof.
destruct(proj1(andb_true_iff _ _)cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|].
exact(QdYm.carry_quote_sound F _ _ cmul YkXS YkXL M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(YkXz F)].
refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|].
exact(QdYm.carry_quote_sound F _ _ csqr YkXS YkXM S ltac:(vm_compute;reflexivity)).
Qed.
Definition YlDR:state2:=List.fold_left(YkVm trial_text) [Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")] (YkVS repriced,sharp_rows).
Lemma YlDS F:good F YlDR.
Proof.
unfold YlDR;apply(YkVo F _ _ _(trial_text_ok F));split;[exact(YkVU _(YlDQ F))|exact(YQS F)].
Qed.
Eval vm_compute in(YaN(fst YlDR) (strlit "p256_verify")).
End QdYn.
Module QdYo.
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
Import Qg1 Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC Qii QdJL QdMG.
  Import QdYC QdYT QdYi Qnx QnI QdJW QaN Qa69 Qbp Qa6Y.
Definition fee_rate:N:=2000000000000.
Definition pair_plan:=QdYi.take_cost trial_text(YFQ,YG4) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdYi.cost_good F trial_text(trial_text_ok F)).
split;[exact YQ7|exact YSk].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YFQ YG4 400(before_mark charge_cut blue_pair) [].
Import QdXq.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbu.Yb9 F YF(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YFQ YG4 400(before_mark charge_cut blue_pair) []2329 s YQ7 YSk front_ok M(knows_none F s)r t k).
Qed.
Import QiX QdPm.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yeh fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YQ7|exact YSk]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(YkkN fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yeh fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(QiX.at_seq _ _ _ _ _ _ _ _).
+exact(YkkN fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdYo.
Module QdYp.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.
Import Qa6j.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb4g a j r in if v<? d then prefix_division a j q v else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb4h a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb4g;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite<-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,Yb4g in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QdYp.
Module QdYq.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qi8 Qa6j QT QU Qa1b QbB Qa0h QE6.
Open Scope N_scope.
Import Qa6k QaZ.
Local Opaque evaluate.
Import QdYp.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<384 ->eval s Yb4k=Some(ValWord(n2w(Yb4g(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb4o _ _ _ A I Small)as Bit.
unfold Yb4k;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLR;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb4m,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya1 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcZ _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya1 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcZ _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4k=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb4g(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4g;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4l,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4l evaluate_body eval QE6.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya1 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcZ _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QE6.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcZ _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4F=Some val)in V.
rewrite(Yb4q y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4J;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End QdYq.
Module QdYr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qi8 Qa6j QT QU QBx QE6.
Open Scope N_scope.
Import Qa6k Qa6l QhO Qa1.
Local Opaque evaluate.
Import Qa6m QdYp QdYq.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb4n,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4n evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2O eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4m,dec_clock s))as[res u]eqn:Body.
destruct(Yb4N Yb4m eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb4s,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4n Yb4r,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4n,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YNX(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4n eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4r evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb4u s)in E.
change Yb4u with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb4s,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb4s,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End QdYr.
Module QdYs.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QaN.
Import extra.
Import Qa3W QcY Qa2Y QjF Qa6.
Import lemmas.
Import Qa6.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ QN.
Import Qa6m QU QT Qaj QcY.
Import Classical.
Import Base Classical.
Import QbY QT QN QJ QaN Qa2j Qa5o Qa5B QU Qa5n Qn1.
Import Qao QlW MessageFields.
Import panSem.
Import QN QT QU Qaj QaN QJ Qn1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ QN QU.
Open Scope N_scope.
Import Qa6m QU QT.
Import extra.
Import QdYr Qfc QdW QcY.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj QcY.
Lemma division_preserves_frame {F} (s t:state 64 F)r:code s=Yi ->Ya s(strlit "b")(n2w 384) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Ygj no_reads YhD(Seq Yb4u Yb4s)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:code s=Yi ->Ya s(strlit "n")n ->entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=QdYr.quotient_result 384 n/\Yx mid=Yx s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.
Lemma YlDT {F} mark target(u s:state 64 F)e f a q:mark(Seq(If e(Raise f a)panLang.Skip)q)=false ->caller_path mark target u(Seq(If e(Raise f a)panLang.Skip)q)s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run; [destruct(FLOOKUP(eshapes s)f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as<-;assumption]end.
Qed.
End QdYs.
Module QdYt.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaN.
Import extra.
Import Qa3W Qa2Y QjF Qa6.
Import lemmas.
Import Qa6 Qaz.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ Qam QN.
Import Qa6m QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbY QT QN QQ QJ QTe QaN Qa2j Qa5o Qa5B QU Qa5n Qn1.
Import Qc2 Qao QlW QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ Qaz QaN Qfr Qa1 QJ Qn1 Qc2 Qac Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdYo QdYT QdYs QdXn Qfc QdW QdYr.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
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
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YT7 entry(YfK(strlit "ev")64)_ v(YdJ entry _ ev 64 V)Loaded)as DM;pose proof(Ye1 entry ev 64 gas V DM G)as Gas;destruct(YZe entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YT7 s(YfK(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye1 s ev 112 msg Ev DM Msg)as M.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YT7 st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybh st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdYs.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YXB _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YPy _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YdD x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdYt.
Module QdYu.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 Qii QdJL Qa6p.
  Import QdYC QdYT QnI QTe QaN Qbp Qa6Y QdYt QdYo QdXn QbY QaA.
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
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yeh fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3P _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YBm fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaD YF charge_tail u)as(j&J).
destruct(Yao6 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YPy _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qc6.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdYu.
Module QdYv.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG Qra QHl QIx QMD QcK QxH QEF Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QCL Qa6p Qa2j QacZ Qbo QbE QdXn.
Local Opaque evaluate Yi guestAst.
  Definition blue_pair:=YOv.
Definition pair_mark(p:prog 64):bool:=match p with|Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "pre_ecrecover") |_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ykq pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Example wrapper_inside:match blue_pair with Seq a b=>excludes_site pair_mark apart a&&excludes_site pair_mark apart b|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
assert(Inside:excludes_site pair_mark apart q=true).
{ revert Edge In;generalize blue_pair;intros p Edge In;destruct p;try discriminate In.
apply andb_true_iff in In as[A B];inversion Edge;subst;assumption. }
pose proof(YaS pair_mark apart apart_closed _ _ _ _ Cu Inside Tail)as Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOv s.
Proof. intros C V e At;rewrite(wrapper_once _ _ C At);exact V. Qed.
End QdYv.
Module QdYw.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QaU QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG QHl QIx QMD Qag Qch QcK QxH QEF Qaf Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdD Qaf Qaq QJ QN.
Import QCL Qa2j QaA3 QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYv Qkp QjS QaU QacZ Qbf QdXn.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile").
Example Ykgm:forallb(YaG run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Ykgm as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOv)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yia entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdYw.
Module QdYx.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QCK Qcq Qc1 QgE Qjm Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat QcP Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah QQ Qac QyU Qai QJ Qab QBa QY QN Qdm QG Qae Qba QHl QIx QMD Qag Qch QcK QxH Qb3 QEF Qhg QAI Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdD Qaj Qaq QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYv QjS QacZ Qaj.
Local Opaque evaluate Yi guestAst.
Import QdYw QYh Qbg8 Qbg9 Q2N Q0I QdU.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yia entry ->late_run lower Yia entry ->YE entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yzn entry child cr msg ->reached Yia entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yia,entry)))).
{ destruct(evaluate(Yia,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y11 input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YE en child)by(change(YE(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhu en child(cr+n2w 103)%w).
{ apply(Yuq entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhu x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuq en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYL input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfR2 input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfw z Yia entry/\reached Yia entry prologue p/\Yl p=Yl entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yek(w2n cr)(globals entry) /\Yhu entry child(cr+n2w 103)%w/\ Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
  assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq0 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHr op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybs op m 120)Open)as Length.
destruct(Yawi op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybs op m 120)Length(Ybs op m 40)(Ybs op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybs op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Yuq x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybw op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycc z p bs tx msg fence first).
{ exact(Yfa z op p _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydh cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YJu cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeg p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgU p entry);[intros Ow;apply YhI;exact(eq_sym Ep)|exact(YgU z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YE;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdYx.
Module QdYy.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaf Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI Qbj Qah QbO Qac QyU Qai QJ Qab QBa QY Qdm QG Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qpa QmO Qld QaO Qlm Qox Qkz QjZ QuB Qsp QsO QDp QAI QMx QCL.
Import QuB Qsp QsO QDp QAI QMx QWb QdNN QbtM QbtL Qa59 QCL QzV QdYv QdYw QdYx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybm s c x ->YN c(strlit "start_child")a ->exists v,reached Ybm s message_site v/\lreach message_site v c x/\YB0 call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YFT(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yaoa)))s)in Root.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMv y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YS4 _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWG(snd Yyt))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N1)|].
destruct(Yap2 _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yyt)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmB _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YFT=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YFT Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold Quc.child_msg_site,Ybm in L;rewrite Yap0 in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSf en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh8X v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Ykly v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh8W en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaox en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->pairs_ok Yfw(Yi0 e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok Yfw z) ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yi0 e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yi0 e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yi0 e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YKR;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDD g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLH;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdYy.
Module QdYz.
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
Import QHo Qb1 QJp QIp QnA Qba QhX QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr Qbj QfE QcW2 QAC Qud Qld Q1B QuH Qku QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf Qbp QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QU QcMY QfJ Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD QbZ Qa5 Qao QaG QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QBc Qqf QcOM QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qt9 Qv1 QAG QQW.
Open Scope N_scope.
Import ListNotations.
Import QZm QcZ0 QcYs Qet QfS QCQ QdYv QdYI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx ->YdH s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yid4 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiUi o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb4(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybw pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yey s h1 ev rec MG1 Ex)Before After(Yed s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y4B s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yklt input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(YklR cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yklu input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yey pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdYz.
Module QdZ0.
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
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdYv QdYy QdYz.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(YklP s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yoa s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdZ0.
Module QdZ1.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QJJ QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QN2 QMD QcK QxH QEF.
Import SiteTracker Qpv Qud QA3 QDI.
Import Qas QOu Qjl.
Import QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI QbO QyU QJ Qab QBa Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa Qld Qkz QjZ QAI Qhg Qqr Qjz QCL.
Import QAI Qhg Qqr Qjz QWb QdNZ QdYy QCL QzV QdYv QdYw QdYx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhqw en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YkmO en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiO z m ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YfzB p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymy g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdZ1.
Module QdZ2.
Import byte.
Import QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ Qqr QWb QiY QO7 QaN Qgv Qtk QHo QGQ QfE Qqe QJp QAC QIp Qld.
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
Import QrB Qsx QmG Qtz Qty Qtl QtA Qxf QtF Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP Qao.
Import SiteTracker QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QT Qag Qch Qjd Qjt QoS Qng Qo6 QbK QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import QaF FrameIterationWork Qah QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw QfL QqM QN QG QlU Qau QwJ Qkf Qv1 QQ7 QHj QlC Qcl QkG QbZ Qkz.
Import QCL QzV.
Open Scope N_scope.
Import ListNotations.
Import QU2 QdYv QdZ1 QdYI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yl h=Yl s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yey x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfo h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YklJ b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qch.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywj input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydz(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymy g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdDf(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeQ input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdZ2.
Module QdZ3.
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
Import QrB QdU Qja QbZ Qd5 Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdYv QdYy QdYz QaF QcYp QU2 QdYI QdZ2.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->eval s Yar=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yey x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(Yicm input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdZ3.
Module QdZ4.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu Qjl.
Import QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QkL QLI QE8 QLA QOI QbO Qac QyU Qai QJ Qab QBa QY QG.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ QOc Qox Qkz QjZ QCL.
Import QWb QCL QzV QdYv QdYw QdYx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ QiY QfT Qlq Qbp Qav Qcj QkL QzQ QNu Qw0 QdMe QdYy QdNd.
  Local Abbreviation creation_calls:=(Yl9[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]Yc4=Some Y7f/\ excludes_site(Yl9[strlit "start_child"])(fun _=>true)(before_mark message_mark Yc4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark YmP)(functions guestAst)=true/\ forallb(YaG message_mark YjP)(functions guestAst)=true/\excludes_site message_mark YjP Ygu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbT g c x ->YN c(strlit "start_child")args ->exists m,reached YbT g Yc4 m/\lreach Yc4 m c x.
Proof.
intros L Here.
pose proof(YvH[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(YvH[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbT gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhq gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Ygfg=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Ygfg extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YbT g0 ->lower<=clock x ->lreach YbT g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Yl9[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ g c x Cut Free(YvH[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y7f in Lv.
destruct(Yf9 _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y7 v).
{ refine(Yld message_mark start v Y7f lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YkmR en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YWC in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdZ4.
Module QdZ5.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qao QyU QJ Qab QBa QY QN QHl QIx QMD QcK QxH QEF Qaf QjZ Qkz Qam.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdD Qaf QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdYv QjS QacZ Qbf.
Local Opaque evaluate Yi guestAst.
Import QdYw QU Qam Qw0 QhM QdNS QaN Qbp.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yvw Yk5.
Definition ca_body:=match Yk5 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Yl9[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)after_msg) /\ Yk5=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yk5/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaG dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(Ygf _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YmB _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdJ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(YvH[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yk5 s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(Ykm4 _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yk5(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YmB _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybh v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFn _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(Ygf _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Ygf _ _ _ _ _ _ In Here No).
Qed.
End QdZ5.
Module QdZ6.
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
Import QbfR QlR QcOX QDp Qya QcN6.
Import QDI QJO QJP QFp QdU Qb3 QT Qag Qch Qjd QbL Qbj QbO QmM QNw QNx QNm QNy QfL Qud Qae.
Import Qtk QgW QxL Qbfh QeB Qat QZ Qhg QU QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QJ Qb0 Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QBa QY QN QkG QG Qay Qas QlU Qkf Qau QcW0.
Import QbfD QbfE SiteTracker QjZ Qkz Qw0 QdMe QOc QdMu QdMv QOu QdMw QdMx QdMy QdMz QdN0 QhM Qjl QEF QcK QA3 Qpv QMD.
Open Scope N_scope.
Import ListNotations.
Import Qbg8 QdN1 QdYv QdYw QdYx QdZ5.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->QJ.entry_call w(strlit "start_child")YfxB p ls rt -> (exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yio w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6E w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfR.create_args=Some vs)in A.
cbn[QbfR.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yi0 en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9B s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoA w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Ycf w s _ _ _ _ _ _(Ya3 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(YvH _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(Ygf _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgJ s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9s en0 z).
{ apply Ygfm;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgJ,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgJ Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiX z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YklF input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YklG bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YklI bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(YklH cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydh cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YJu cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya7 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yo by lia;lia.
Qed.
End TrackCache.
End QdZ6.
Module QdZ7.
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
Import Qtk QZZ QgW QzQ QGb QLm QZ QcMY QfJ Qtp Qtj Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r Qkf Qau QrB QoD Qan Qa5 Qao QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QeK QN QG Qri Qas.
Import QdS Qaf QKa QBc Qda QlU QkR Qa0 Qla QcOM QkL Qyq QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMs QdMt QdN1 Qmm QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Import QbO Qv1 QdYv QdZ4 QdZ6 Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfF d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfF d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbT)as ->.
{ rewrite(Qch.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbI _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Ykl2 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklB input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Ykky cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd3 a pre en bs tx Eq Spre))].
refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbT en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Yaa _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfxB)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdZ7.
Module QdZ8.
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
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QZ QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL Qls QaQ QN QG QlX Qri.
Import QlU Qau QwJ Qla QrY QdN Qkf Qv1.
Open Scope N_scope.
Import QdYv QdZ7.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(YfF d)h ->Yl h=Yl s ->pairs_ok(YfF d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Ykv s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyA s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(Yoa s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdZ8.
Module QdZ9.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG Qra QHl QIx QMD Qch QcK QxH QEF Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QCL Qa6p Qa2j QaA3 Qfr QacZ Qbo QbE QdXn.
Local Opaque evaluate Yi guestAst.
  Module G1.
Definition msm_body:=Yh guestFn_pre_bls_g1_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g1_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g1_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ykq pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_g1_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yki name,s)=(None,t) ->False.
Proof.
unfold Yki;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yki name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yki name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yki in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZs _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Ygf _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZs _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Ygf _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOv s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOv s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End G1.
Module G2.
Definition msm_body:=Yh guestFn_pre_bls_g2_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g2_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g2_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ykq pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_bls_g2_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yki name,s)=(None,t) ->False.
Proof.
unfold Yki;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yki name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yki name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yki in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZs _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Ygf _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZs _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Ygf _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOv s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOv s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End G2.
End QdZ9.
Module QdZA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qi8 Qa6j QT QU Qa1b QbB Qa0h QE6.
Open Scope N_scope.
Import Qa6k QaZ.
Local Opaque evaluate.
Import QdYp.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<1000 ->eval s Yb4k=Some(ValWord(n2w(Yb4g(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb4o _ _ _ A I Small)as Bit.
unfold Yb4k;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLR;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb4m,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya1 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcZ _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya1 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcZ _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4k=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb4g(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4g;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4l,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4l evaluate_body eval QE6.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya1 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcZ _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QE6.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcZ _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4F=Some val)in V.
rewrite(Yb4q y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4J;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End QdZA.
Module QdZB.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qi8 Qa6j QT QU QBx QE6.
Open Scope N_scope.
Import Qa6k Qa6l QhO Qa1.
Local Opaque evaluate.
Import Qa6m QdYp QdZA.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb4n,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4n evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2O eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4m,dec_clock s))as[res u]eqn:Body.
destruct(Yb4N Yb4m eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb4s,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4n Yb4r,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4n,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YNX(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4n eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4r evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb4u s)in E.
change Yb4u with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb4s,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb4s,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End QdZB.
Module QdZC.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ QN QU.
Open Scope N_scope.
Import Qa6m QU QT.
Import extra.
Import QdZB Qfc QdW QcY.
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj QcY.
Lemma division_preserves_frame {F} (s t:state 64 F)r d: (d=160 \/d=288 \/d=1000) ->code s=Yi ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Width C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
destruct Width as[-> | [-> | ->]];change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Ygj no_reads YhD(Seq Yb4u Yb4s)ltac:(reflexivity)s t r C E).
Qed.
Lemma YlDU {F}(s mid:state 64 F)d n pc ls rt v: (d=160 \/d=288 \/d=1000) ->code s=Yi ->lookup_code(code s)(strlit "udivmod")[ValWord n;ValWord(n2w d)]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=QdZB.quotient_result d n/\Yx mid=Yx s.
Proof.
intros Width C Look Run.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width d ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ d Width C eq_refl Run)]end.
Qed.
Definition bytes(g:bool):N:=if g then 160 else 288.
Definition multiplier(g:bool):N:=if g then 12000 else 22500.
Definition discount(g:bool):N:=if g then 519 else 524.
Definition limit(g:bool):N:=if g then 4817 else 2544.
Lemma YlDV g n:n<=2^32 ->let k:=n/bytes g in(128<k ->w2n(n2w(w2n(n2w(k*multiplier g*discount g):word 64)/1000):word 64)<=30002500) ->k<=limit g.
Proof.
intros Size k Paid;destruct(N.le_gt_cases k 128)as[H|H];[destruct g;cbn[limit];lia|].
specialize(Paid ltac:(lia)).
assert(Small:k<=2^32)by(unfold k;destruct g;cbn[bytes];lia).
destruct g;cbn[multiplier discount limit]in*;rewrite !w2n_n2w in Paid;change(dimword 64)with 18446744073709551616 in Paid;rewrite !N.mod_small in Paid by lia;lia.
Qed.
End QdZC.
Module QdZD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ QN QU.
Open Scope N_scope.
Import Qa6m QU QT.
Import extra.
Import QdZB Qfc QdW Qaj QdZC.
Import lemmas.
Import ListNotations.
Definition YlDW(g:bool):list(exp 64):= [Panop Mul[Panop Mul[Var Local(strlit "k");panLang.Const(n2w(multiplier g))];Var Local(strlit "discount")];panLang.Const(n2w 1000)].
Lemma YlDX {F} g(s mid:state 64 F)k pc ls rt v:code s=Yi ->Ya s(strlit "k")(n2w k) ->Ya s(strlit "discount")(n2w(discount g)) ->QJ.entry_call s(strlit "udivmod")(YlDW g)pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=QdZB.quotient_result 1000(n2w(k*multiplier g*discount g)) /\Yx mid=Yx s.
Proof.
intros C K D(vs&Args&Look&_)Run.
cbn[YlDW extra.OPT_MMAP eval]in Args;rewrite K,D in Args.
change(Some[ValWord(((n2w k:word 64)*n2w(multiplier g))*n2w(discount g))%w;ValWord(n2w 1000)]=Some vs)in Args.
rewrite !word_mul_n2w in Args;injection Args as<-.
exact(YlDU s mid 1000 _ pc ls rt v ltac:(lia)C Look Run).
Qed.
End QdZD.
Module QdZE.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ QN QU.
Open Scope N_scope.
Import Qa6m QU QT.
Import extra.
Import QdZB Qfc QdW QcY.
Import asm.
Import lemmas.
Import QdZC Qaj QcY.
Local Opaque evaluate Yi.
Definition YlDY(g:bool):prog 64:=Yh(if g then guestFn_bls_g1_msm_discount else guestFn_bls_g2_msm_discount).
Definition YlDZ(g:bool):=if g then strlit "bls_g1_msm_discount" else strlit "bls_g2_msm_discount".
Lemma YlDa {F} g(s t:state 64 F)k v:Ya s(strlit "k")k ->128<w2n k ->evaluate(YlDY g,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w(discount g)).
Proof.
intros K Big E.
assert(Test:eval s(Cmp Lower(panLang.Const(n2w 128)) (Var Local(strlit "k")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 128:word 64))with 128;rewrite(proj2(N.ltb_lt _ _)Big);reflexivity. }
destruct g;unfold YlDY,Yh in E;cbn[guestFn_bls_g1_msm_discount guestFn_bls_g2_msm_discount body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;cbn[ValWord]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate;injection E as<- _;reflexivity.
Qed.
Lemma YlDb {F} g(s mid:state 64 F)k p ls rt v:code s=Yi ->Ya s(strlit "k")k ->entry_call s(YlDZ g) [Var Local(strlit "k")]p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->Yx mid=Yx s/\(128<w2n k ->v=ValWord(n2w(discount g))).
Proof.
intros C K(vs&Args&Look&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(YlDZ g)=Some([(strlit "k",One)],(YlDY g,One)))by(destruct g;vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>split;[exact(Ygj no_reads YhD(YlDY g)ltac:(destruct g;reflexivity)en mid _ C Run)|intro H;exact(YlDa g en mid k v eq_refl H Run)]end.
Qed.
End QdZE.
Module QdZF.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qa3W QaN.
Import extra.
Import Qa3W Qa2Y QjF Qa6.
Import lemmas.
Import Qa6 Qaz.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ Qam QN.
Import Qa6m QT.
Import Classical.
Import Base Classical.
Import QbY QT QN QJ QaN Qa2j Qa5o Qa5B Qa5n.
Import Qc2 Qao QlW QZ Qam MessageFields.
Import panSem.
Import QN QT Qam QZ Qaz QaN Qfr Qa1 QJ Qc2 Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfc QdW QdYr.
Import ListNotations.
Definition YlDc:exp 64:=RField 0(Var Local(strlit "gasq")).
Definition YlDd:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[YlDc].
Lemma YlDe {F}(s t:state 64 F)ev gas q:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->eval s YlDc=Some(ValWord q) ->evaluate(YlDd,s)=(None,t) ->w2n q<=30002500.
Proof.
intros C V G Cap A Run.
unfold YlDd in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YT7 entry(YfK(strlit "ev")64)_ v(YdJ entry _ ev 64 V)Loaded)as DM;pose proof(Ye1 entry ev 64 gas V DM G)as Gas;destruct(YZe entry mid ev gas q ret V eq_refl Gas Call0)as(after&_&Paid)end.
lia.
Qed.
End QdZF.
Module QdZG.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ QU QQ.
Open Scope N_scope.
Import Qa6m QU QT QQ.
Import extra.
Import QdZB Qfc QdW Qaj QdZC.
Import lemmas.
Import ListNotations.
Import QZ QdZD QdZE QdZF Qn1 QTe Qac.
Definition YlDf(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition YlDg g(q:prog 64):prog 64:=DecCall(strlit "discount")One(YlDZ g)[Var Local(strlit "k")] (DecCall(strlit "gasq")(Comb[One;One])(strlit "udivmod")(YlDW g)(Seq YlDd q)).
Lemma YlDh {F} g n(s u t:state 64 F)ev gas q:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->n<=2^32 ->Ya s(strlit "k")(n2w(n/bytes g)) ->caller_path YlDf(Seq YlDd q)u(YlDg g q)s ->evaluate(YlDd,u)=(None,t) ->Ya u(strlit "k")(n2w(n/bytes g)) /\n/bytes g<=limit g.
Proof.
intros M Ev Gas Cap Fit K P Paid.
pose proof(path_mapped _ _ _ _ M(YPy _ _ _ _ _ P _ _(reached_root _ _)))as Mu.
unfold YlDg in P.
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl P)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl Next)as(pc' &ls' &rt' &v&fin&En' &Run' &Hit).
assert(Here:forall z:state 64 F,caller_path YlDf(Seq YlDd q)u(Seq YlDd q)z->u=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit)in Paid,Mu|-*.
split;[exact K|].
refine(YlDV g n Fit _);intro Large.
assert(Keq:w2n(n2w(n/bytes g):word 64)=n/bytes g).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;destruct g;cbn[bytes];lia]. }
destruct(YlDb g s mid _ pc ls rt val(proj1 M)K En Run)as[Keep D].
specialize(D ltac:(rewrite Keq;exact Large));subst val.
pose proof(YI _ _ _ _ Run ltac:(exact M))as Mm.
destruct(YlDX g(set_var(strlit "discount")(ValWord(n2w(discount g)))(set_locals(locals s)mid))fin(n/bytes g)pc' ls' rt' v(proj1 Mm)K eq_refl En' Run')as[Ans Keep'].
subst v.
unfold Yx in Keep,Keep';injection Keep as Mem Gl;injection Keep' as Mem' Gl'.
change(memory fin=memory mid)in Mem';change(globals fin=globals mid)in Gl'.
rewrite<-Gl,<-Gl' in Ev;unfold Yj in Gas;rewrite<-Mem,<-Mem' in Gas.
exact(YlDe _ t ev gas _(proj1 Mu)Ev Gas Cap eq_refl Paid).
Qed.
End QdZG.
Module QdZH.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaN.
Import extra.
Import Qa3W Qa2Y QjF Qa6.
Import lemmas.
Import Qa6.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ Qam QN.
Import Qa6m QU QT QQ Qaj.
Import Classical.
Import Base Classical.
Import QbY QT QN QQ QJ QaN Qa2j Qa5o Qa5B QU Qa5n Qn1.
Import Qc2 Qao QlW QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaN QJ Qn1 Qc2 Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdYs QdXn Qfc QdW QdYr.
Import ListNotations.
Import QdZG QdZC QdZF.
Definition msm(g:bool):prog 64:=Yh(if g then guestFn_pre_bls_g1_msm else guestFn_pre_bls_g2_msm).
Definition YlDi g:prog 64:=match msm g with|Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))))=>q|_=>panLang.Skip end.
Definition at_count g:renv:=[(strlit "k",(0,limit g))].
Definition input_prefix g:prog 64:=Dec(strlit "msg")One(panLang.Load One(YfK(strlit "ev")112)) (Dec(strlit "n")One(panLang.Load One(QU.increment(strlit "msg")(n2w 96))) (Seq(If(Cmp asm.Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 10)))panLang.Skip) (DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod")[Var Local(strlit "n");panLang.Const(n2w(bytes g))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "qr")))(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 10)))panLang.Skip) (Dec(strlit "k")One(RField 0(Var Local(strlit "qr")))(YlDg g(YlDi g))))))).
Lemma YlDj g:msm g=input_prefix g.
Proof. destruct g;reflexivity. Qed.
Lemma YlDk {F} g(s caller t:state 64 F):mapped s->frame_values s->caller_path YlDf(Seq YlDd(YlDi g))caller(msm g)s->evaluate(YlDd,caller)=(None,t)->knows caller(at_count g).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)P Paid.
rewrite YlDj in P;unfold input_prefix in P.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YT7 s(YfK(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye1 s ev 112 msg Ev DM Msg)as M.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YT7 st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybh st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct En as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
destruct(YlDU(set_var(strlit "n")(ValWord n)st)mid(bytes g)n pc ls rt val ltac:(destruct g;cbn[bytes];lia) (proj1 Map)Look Run)as(-> &Keep).
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YXB _ _ _ ss _ _ ee _(n2w(w2n n/bytes g))eq_refl eq_refl B)as Hit end.
pose proof(YI _ _ _ _ Run ltac:(exact Map))as Mm.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
lazymatch type of Hit with caller_path _ _ _ _ ?ss=>destruct(YlDh g(w2n n)ss caller t ev gas(YlDi g)Mm Ev Gas Cap Fit eq_refl Hit Paid)as[K Small]end.
intros x a u A V;unfold at_count in A;cbn[rassoc]in A;destruct(YdD x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
rewrite K in V;injection V as<-;apply inside_of;cbn[fst snd].
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;destruct g;cbn[limit]in Small;lia].
Qed.
End QdZH.
Module QdZI.
Import Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 QeD Qbr QT QoM Qpn QpN QsI QjP Qjg.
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
Import Qgp QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QaF QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QeD.
Import QZ QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab QY Qoj QqA QQ QN Qht QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK Qmm QcN QcO QQ Qhq.
Import QaF FrameIterationWork Qor.
Import Qxc Qyd Qxl QwW.
Open Scope N_scope.
Import Qx6 Qjl.
Import QeD Qet QfS Qa3 QfE QwW Qxl Qor SiteTracker QCL QhM QU2 Qv0 IRBackCapBuilderShift Qri.
Import QdYC QdYv QdN3 QdN4 QdZ0 QdZ3 QdZ8 QdXn.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yli x ->Yl s=Yl x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YE in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YklM x ev credit Act Pot)as Low.
split;[apply(YsB x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybk,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ Yos YklN))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ Yos YklN))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfF d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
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
  Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "run_precompile"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(YtM(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YtI start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Yhh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YoH(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Yhh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YklL f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->forall e,reached YR s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YWA 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YxH 3 _ _ _ _ At)(YCv 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YxH 3 _ _ _ _ He))as V.
exact V.
Qed.
End QdZI.
Module QdZJ.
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
Import Qg1 Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC Qii QdJL QdMG.
  Import QdYC QdYT QdYi Qnx QnI QdJW QaN Qa69 Qbp Qa6Y.
Definition fee_rate:N:=450000000000000.
Definition pair_plan:=QdYi.take_cost trial_text(YFQ,YG4) (Row 400 "bls_pairing_exec" [top;(0,11184810);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdYi.cost_good F trial_text(trial_text_ok F)).
split;[exact YQ7|exact YSk].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,11184810))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YFQ YG4 400(before_mark charge_cut blue_pair) [].
Import QdXq.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbu.Yb9 F YF(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YFQ YG4 400(before_mark charge_cut blue_pair) []2329 s YQ7 YSk front_ok M(knows_none F s)r t k).
Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->knows s at_k->Yeh fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YQ7|exact YSk]. }
exact(YkkN fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
Qed.
End QdZJ.
Module QdZK.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaN.
Import extra.
Import Qa3W Qa2Y QjF Qa6.
Import lemmas.
Import Qa6.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ Qam QN.
Import Qa6m QU QT QQ Qaj.
Import Classical.
Import Base Classical.
Import QbY QT QN QQ QJ QaN Qa2j Qa5o Qa5B QU Qa5n Qn1.
Import Qc2 Qao QlW QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ QaN QJ Qn1 Qc2 Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdZJ QdYT QdYs QdXn Qfc QdW QdYr.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ knows caller at_k.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YT7 s(YfK(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye1 s ev 112 msg Ev DM Msg)as M.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YT7 st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybh st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdYs.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YXB _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YdD x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdZK.
Module QdZL.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 Qii QdJL Qa6p.
  Import QdYC QdYT QnI QTe QaN Qbp Qa6Y QdZK QdZJ QdXn QbY QaA.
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
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yeh fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3P _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YBm fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaD YF charge_tail u)as(j&J).
destruct(Yao6 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YPy _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qc6.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdZL.
Module QdZM.
Import Base Classical.
Import panLang.
Import panSem.
Import QaN QJ QaA QbY.
Open Scope N_scope.
Fixpoint before_mark(mark:prog 64->bool) (p:prog 64):prog 64:=if mark p then Skip else match p with|Dec k sh e b=>Dec k sh e(before_mark mark b) |Seq a b=>Seq a(before_mark mark b) |DecCall k sh f args b=>DecCall k sh f args(before_mark mark b) |_=>p end.
Lemma before_target mark p:mark p=true ->before_mark mark p=Skip.
Proof. destruct p;intro H;cbn[before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
  Lemma YlDl {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall z,evaluate(before_mark mark p,s)=(None,z) ->globals u=globals z.
Proof.
intro Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros z E.
- rewrite(before_target _ _ On),evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity.
- cbn[before_mark]in E;rewrite Off in E.
assert(Test:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact Sh).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V,Test in E.
destruct(evaluate(before_mark mark b,_))as[r t]eqn:R;injection E as -> <-;exact(IH t eq_refl).
- cbn[before_mark]in E;rewrite Off,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,A in E;exact(IH z E).
- cbn[before_mark]in E;rewrite Off in E.
destruct Entry as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
assert(Shapes:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,Call,Shapes in E.
destruct(evaluate(before_mark mark q,_))as[r t]eqn:R;injection E as -> <-;exact(IH t eq_refl).
Qed.
End QdZM.
Module QdZN.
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
Import Qg1 Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC Qii QdJL QdMG.
  Import QdYC QdYi Qnx QnI QdJW QaN Qa69 Qbp Qa6Y QdZG QdZH QdZC QdZF QdXq.
Definition YlDm(g:bool):=if g then "bls_g1_msm_exec" else "bls_g2_msm_exec".
Definition YlDn g:=QdYi.take_cost trial_text(YFQ,YG4) (Row 400(YlDm g) [top;(0,limit g);top]).
Lemma YlDo g F:good F(YlDn g).
Proof.
unfold YlDn;apply(QdYi.cost_good F trial_text(trial_text_ok F)).
split;[exact YQ7|exact YSk].
Qed.
Definition charge_tail g:=Seq YlDd(YlDi g).
Lemma cut_ok g:normal_tail YlDf(strlit "") (msm g)=Some(charge_tail g).
Proof. destruct g;reflexivity. Qed.
Definition tail_table g:=least curves(known(fst(YlDn g))(snd(YlDn g))).
Definition fee_rate:N:=1000000000000.
Definition paid_tail g:=tier fee_rate(tail_table g)no_loops 100(at_count g) (charge_tail g).
Definition paid_front g:=body_price YFQ YG4 400(before_mark YlDf(msm g)) [].
Import QiX QdPm.
Definition YlDp(g:bool):N:=if g then 4651 else 4653.
Lemma tail_ok g:paid_tail g=Some 123.
Proof. destruct g;vm_cast_no_check(eq_refl(Some 123)). Qed.
Lemma front_ok g:match paid_front g with Some o=>rc o=?YlDp g|None=>false end=true.
Proof. destruct g;vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine g {F}:@Qbu.Yb9 F YF(before_mark YlDf(msm g)) (YlDp g).
Proof.
intros s r t k M;exact(body_from_known YFQ YG4 400(before_mark YlDf(msm g)) [] (YlDp g)s YQ7 YSk(front_ok g)M(knows_none F s)r t k).
Qed.
Lemma debit_ok g:tier fee_rate(tail_table g)no_loops 100[]YlDd=Some 36.
Proof. destruct g;vm_compute;reflexivity. Qed.
Local Opaque tier at_count.
Lemma priced_tail g {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(YlDd,s)=(None,t)->knows s(at_count g))->Yeh fee_rate s(charge_tail g)123.
Proof.
intros M H K;pose proof(YlDo g F)as[Env Rows].
assert(T:holds(charge_tail g)s(tail_table g)).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YQ7|exact YSk]. }
destruct(classic(exists u,evaluate(YlDd,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);pose proof(tail_ok g)as Fee;unfold paid_tail in Fee.
exact(YkkN fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat(charge_tail g) (at_count g)123 s Fee(reached_root _ _)M H K).
- change(Yeh fee_rate s(Seq YlDd(YlDi g)) (1+(36+86))).
refine(QiX.at_seq _ _ _ _ _ _ _ _).
+exact(YkkN fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat YlDd[]36 s(debit_ok g) (reached_child _ _ _ _ _ _(reached_root(Seq YlDd(YlDi g))s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdZN.
Module QdZO.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 Qii QdJL Qa6p.
  Import QdYC QnI QTe QaN Qbp Qa6Y QdZL QdZM QdZG QdZH QdZN QdXn QbY QaA.
Lemma YlDq {F} g(s:state 64 F):mapped s->has_heap s->frame_values s->Yeh fee_rate s(msm g)4775.
Proof.
intros M H V r t k E Nt W.
assert(Floor:floor_ok(before_mark YlDf(msm g))=true)by(destruct g;vm_compute;reflexivity).
assert(Cap:YlDp g<=4653)by(destruct g;cbn[YlDp];lia).
destruct(Yb3P _ _ _ _(cut_ok g)s)as[[BE BW]|(u&Path)].
- refine(YBm fee_rate s _ 4775 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine g s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaD YF(charge_tail g)u)as(j&J).
destruct(Yao6 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine g s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped(msm g)s(charge_tail g)u M(YPy _ _ _ _ _ Path(msm g)s(reached_root _ _)))as Mu.
pose proof(YlDl _ _ _ _ _ Path z PE)as Same.
destruct(YeC _ s z _ Floor M H PE eq_refl)as[Le Hu].
unfold has_heap in Hu;rewrite<-Same in Hu.
destruct(priced_tail g u Mu Hu(fun v=>YlDk g s u v M V Path)r last j Run Nt J)as[Paid G].
pose proof(N.mul_le_mono_l _ _ fee_rate Le)as Bound.
split;[unfold owed,Qc6.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdZO.
Module QdZP.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QQ QaI QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN QG Qa3.
Import Qrc QcU Qgw Qpe Qh0 Qbr Qac QT QsI Qjg.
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
Import Qgp QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QT Qch Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QJ Qab Qoj QQ QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK QcN QcO Qdq QQ.
Import FrameIterationWork.
Import Qxc.
Open Scope N_scope.
Import Qjl.
Import Qet Qa3 SiteTracker QCL QhM Qv0 IRBackCapBuilderShift.
Import QdYC QdYv QdXn.
Local Opaque evaluate Yi guestAst evaluate_decls.
Import Qaq Qa2j QdZ9 QdZH QhM.
Import ListNotations.
Definition YlDr {F} root(start:state 64 F):=forall g e,reached root start(msm g)e ->mapped e ->frame_values e.
Definition targets:=[strlit "run_precompile"].
Definition allows1 f:=negb(bool_decide(f=strlit "pre_bls_g1_msm")).
Lemma cut1:List.forallb(YtM targets G1.pair_mark allows1) (functions guestAst)=true/\ excludes_site G1.pair_mark allows1 YR=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reach1 {F} (s:state 64 F):mapped s -> (forall x,reached YR s YOv x ->mapped x ->frame_values x) ->G1.pairs_ok YR s.
Proof.
intros M A e R.
destruct(YoH targets G1.pair_mark allows1(proj1 cut1)YR s _ _(proj1 M) (proj2 cut1)R G1.pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named,targets in N;cbn[List.existsb]in N;apply Bool.orb_true_iff in N as[N|N];[apply bool_decide_spec in N;subst f|discriminate].
pose proof(path_mapped _ _ _ _ M Ac)as My.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Eq:bodyof(strlit "run_precompile")=YOv)by(vm_compute;reflexivity).
rewrite Eq in Eb;subst b.
assert(At:reached YR s YOv(set_locals ls(dec_clock y))).
{ eapply reached_child;[exact Ac|];destruct c;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En. }
exact(G1.route_msm(set_locals ls(dec_clock y)) (proj1 My) (A _ At My)e Inside).
Qed.
Definition allows2 f:=negb(bool_decide(f=strlit "pre_bls_g2_msm")).
Lemma cut2:List.forallb(YtM targets G2.pair_mark allows2) (functions guestAst)=true/\ excludes_site G2.pair_mark allows2 YR=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reach2 {F} (s:state 64 F):mapped s -> (forall x,reached YR s YOv x ->mapped x ->frame_values x) ->G2.pairs_ok YR s.
Proof.
intros M A e R.
destruct(YoH targets G2.pair_mark allows2(proj1 cut2)YR s _ _(proj1 M) (proj2 cut2)R G2.pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named,targets in N;cbn[List.existsb]in N;apply Bool.orb_true_iff in N as[N|N];[apply bool_decide_spec in N;subst f|discriminate].
pose proof(path_mapped _ _ _ _ M Ac)as My.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Eq:bodyof(strlit "run_precompile")=YOv)by(vm_compute;reflexivity).
rewrite Eq in Eb;subst b.
assert(At:reached YR s YOv(set_locals ls(dec_clock y))).
{ eapply reached_child;[exact Ac|];destruct c;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En. }
exact(G2.route_msm(set_locals ls(dec_clock y)) (proj1 My) (A _ At My)e Inside).
Qed.
Theorem YlDs:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->YlDr YR s).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE QdZI.done_pairs_hold)).
intros input ctxt s0 k[(M&_)P]s t At Run g e R _.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct g;[exact(reach1 s Ms(P s t At Run)e R)|exact(reach2 s Ms(P s t At Run)e R)].
Qed.
End QdZP.
Module Qxu.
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
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC QdJW Qii QdJL Qa6g Qa6p QdYB QdMG.
  Import QdYu QdYT QdYo QdYn.
Definition lean_rate:N:=2000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->Yw6 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YCW root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yb8 Yfe)sharp_rows.
Definition curves:rows_fun:=known YFQ YG4.
Definition digits:rows_fun:=least base_rows(known(fst Y7q) (snd Y7q)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YkkN lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n) ->Ycq lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycq lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Lemma check_ecrecover:Yei(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yei(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yei(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlDR)(snd YlDR)).
Lemma check_p256:Yei(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Definition modexp_paid:N:=Eval vm_compute in match grown digits(Yh guestFn_pre_modexp)with Some n=>n|None=>0 end.
Print modexp_paid.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbU:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_modexp:Yei(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.
Lemma new_computed:Yei(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yi1 root start Yfe Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YFQ YG4 YQ7 YSk)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Y7q).
{ exact(YlDA F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QdZP.YlDr root start/\ forall s,reached root start blue_pair s->mapped s->QdXn.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Ycq lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YeG _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YeG _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YeG _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(YeG _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlDS F))(proj2(YlDS F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QGR.YNC QdZN.fee_rate lean_rate s(QdZH.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdZO.YlDq true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QGR.YNC QdZN.fee_rate lean_rate s(QdZH.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdZO.YlDq false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YeG _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycq lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->YbF lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start YmG s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->YbF lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (YeG _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qxu.
Module QdZQ.
Import Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QaI QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr QT QoM Qpn QpN QsI QjP Qjg.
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
Import QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab Qoj QqA QN Qht QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 QcK Qmm QcN QcO.
Import FrameIterationWork.
Import Qxc Qyd.
Open Scope N_scope.
Import Qx6 Qjl.
Import Qet Qa3 SiteTracker QCL QU2 IRBackCapBuilderShift.
Import QdYC QdYD QdYE QdYK QdYN QdYS.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->Qxu.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ QdZP.YlDs QdYh.done_pairs_hold)QdNj.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End QdZQ.
Module QGD.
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
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl QtG Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Lemma pre_entry {F} root(start:state 64 F)n:YbF lean_rate root start run_body n ->Ycq lean_rate root start(Yeu n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)Qxb.run_decl)). subst body.
exact(P s R M H).
Qed.
End QGD.
Module QdZR.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qap QN QT Qbe QbQ QdW Qfc Qxb Qii Qf5 QnI Qmy Qln Qny QbP QHT QhL QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe3 QaA QbY Qap QbP QT QN QdW QhL Qbe Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 QNK Qvd.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition field_low:YoP:=Yl4x|+ (strlit "fn_mul",Yl4l).
Lemma YlDt F:@Ydp F(YaN field_low).
Proof.
refine(Yy0 _ _ _ _ _).
- unfold Yl4x;apply sink_sound;[exact(Ykee F)|apply List.Forall_app;exact(conj(Yl4w F)(YQS F))].
- refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl4m F)].
Qed.
Definition YlDu:=sink sharp_rows 300 field_low(strlit "secp256k1_recover").
Definition YlDv:N:=Eval vm_compute in match YaN YlDu(strlit "secp256k1_recover")with Some n=>n|None=>0 end.
Lemma curve_checked:YkeA(YaN YlDu) "secp256k1_recover" YlDv=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem YlDw F:@Yb9 F YF(Yh guestFn_secp256k1_recover)YlDv.
Proof.
refine(YkeB YlDu "secp256k1_recover" _ _ _ ltac:(vm_compute;reflexivity)curve_checked).
unfold YlDu;apply sink_sound;[exact(YlDt F)|exact(YQS F)].
Qed.
Print YlDv.
Definition YlDx:N:=sharp_steps 0.
Print YlDx. Eval vm_compute in YlDx.
Definition YlDy:N:=Eval vm_compute in YlDv+2*YlDx+30000.
Print YlDy.
Definition YlDz:specs:=[(strlit "u256_is_zero",Yfq 200);(strlit "u256_lt",Yfq 200);(strlit "u256_gt",Yfq 300); (strlit "heap_mark",Yfq 100);(strlit "alloc",Yfq 100);(strlit "heap_release",Yfq 100); (strlit "rlp_put_u256",priced(fun _=>Yhwa)(fun vs v=>written 1 41(YAC vs)v)); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yss(w2n n)|_=>0 end)YMW); (strlit "rlp_encode_word",priced(fun _=>380)(fun vs v=>written 1 9(YAC vs)v)); (strlit "rlp_list_header_len",priced(fun _=>128)(fun _=>YEB 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390)(fun vs v=>written 1 9(YAC vs)v)); (strlit "keccak256",priced sharp_price YkQL);(strlit "secp256k1_recover",Yfq YlDv); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiH(w2n n)|_=>0 end)copied)].
Lemma YlE0 F:@specs_ok F YlDz.
Proof.
unfold YlDz;apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 300 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply YhwT|apply specs_cons;[apply YPY|apply specs_cons;[apply YhwU|]]].
apply specs_cons;[apply Yhwb|apply specs_cons;[apply YhwG|apply specs_cons;[apply YhwC|]]].
apply specs_cons;[apply Yhw7|apply specs_cons;[apply YhwD|apply specs_cons;[apply keccak_spec|]]].
apply specs_cons;[eapply(YuY F _ _ _ _ _);[look_up|exact(YlDw F)]|].
apply specs_cons;[apply Y7V|apply specs_nil].
Qed.
End QdZR.
Module QdZS.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QhL QsF QdIn.
Import IRBackCapDecoderItems QPl Qab Qmb QdIq.
Import QdTo QdTp.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
  Definition YlE1(n:N):N:=match n with 0=>57|_=>Yl4o n end.
Definition YOJ:N:=120.
Definition three_cells(w:world) (node node':word 64):Prop:=ordinaryDomain node/\ordinaryDomain(node+n2w 40)%w/\ordinaryDomain(node+n2w 48)%w/\ Ygo w node=n2w 2/\Ygo w(node+n2w 40)%w=n2w 0/\Ygo w(node+n2w 48)%w=node'.
Section Walk.
Variable F:Type.
Lemma YlE2 n:n<>0 ->YlE1 n=Yl4o n.
Proof. destruct n;[intro H;contradiction H;reflexivity|reflexivity]. Qed.
Theorem YlE3:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YlE1(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)YhvZ eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
destruct(N.eq_dec(w2n n)0)as[Z|Nz].
2:{ rewrite(YlE2 _ Nz)in*;apply YhvY;intros;[apply Hx|apply Hr;[|exact I]];unfold Y3J,YhvV,YhvW,Yl4o in*;lia. }
replace n with(n2w 0:word 64)in*by(rewrite<-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in*;change(YlE1 0)with 57 in*.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with|- goes _ _(While _ _) ?l _ ?c _ _ _ _=>apply(Ye0(fun e _ k=>e=l/\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal(n2w 0) (n2w _)then _ else _)<>_|- _=>apply H;reflexivity end.
Qed.
Lemma YlE4:Ymo(fun _=>false) (Yh guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma memeq_reads s t r:code s=Yi ->evaluate(Yh guestFn_memeq,s)=(r,t) ->memory t=memory s/\globals t=@globals 64 F s.
Proof.
intros C E;split.
- exact(YDy(fun u:state 64 F=>memory u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ YlE4 s t r C E).
- exact(YDy(fun u:state 64 F=>globals u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ YlE4 s t r C E).
Qed.
Definition YlE5:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>(forall k,k<=YlE1(w2n n) ->kx k) /\forall v k,k<=YlE1(w2n n) ->kr v w k|_=>False end.
Theorem quiet_ok:@spec_ok F(strlit "memeq")YlE5.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
assert(B:body=Yh guestFn_memeq)by(rewrite YhvZ in D;injection D as _<- _;reflexivity).
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as[Hx Hr].
pose proof(YlE3 ps body sh D s w _(fun j=>j<=YlE1(w2n n)) (fun _ _ j=>j<=YlE1(w2n n))M W L Sh(conj(fun j Q=>Q) (fun _ _ j Q _=>Q))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx _ Q).
destruct Q as(w' &_&Q);exists w;split;[|exact(Hr _ _ Q)].
subst body;destruct(memeq_reads s t _(proj1 M)E)as[E1 E2];destruct W as[W1 W2];split;[rewrite E1;exact W1|intro x;rewrite E2;apply W2].
Qed.
Definition node_table:specs:=[(strlit "memeq",YlE5);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact quiet_ok|apply specs_cons;[exact(mpt_fail_ok F)|apply specs_nil]]. Qed.
Lemma YlE6 n:YlE1 n<=Yl4o n.
Proof. unfold YlE1,Yl4o;destruct n;lia. Qed.
  Lemma YlE7 pos node nibs n w:w2n pos<=w2n n ->goes node_table 40 YAl(walking pos node nibs n)w 0(fun k=>k<=walk_round(w2n n)) (fun _ _ k=>k<=walk_round(w2n n)) (fun l _ k=>k<=walk_round(w2n n) /\ordinaryDomain node/\exists pos' node',l=walking pos' node' nibs n/\w2n pos'<=w2n n/\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos/\k<=YOJ/\three_cells w node node')) (fun _ _ k=>k<=walk_round(w2n n)).
Proof.
intro Le;unfold YAl,walking;cbn[snd YaIF Yh guestFn_trie_walk panLang.body];open_step;unfold node_table,YlE5;look.
all:unfold after,walk_round in*;tests.
all:try match goal with K:_<=YlE1(w2n ?x) |- _=>assert(w2n x<=w2n n)by(first[match goal with Q:x=(_-_)%w|- _=>rewrite Q,sub_value by exact Le;lia end|match goal with Q:w2n x<=w2n(_-_)%w|- _=>rewrite sub_value in Q by exact Le;lia end]);idtac end.
all:try match goal with K:_<=YlE1 ?x|- _=>pose proof(YlE6 x);unfold Yl4o in*end.
all:try lia.
all:repeat match goal with H:context[(?a+n2w 0)%w] |- _=>rewrite(proj1 WORD_ADD_0)in H end;try assumption.
- match goal with Q:w2n ?x<=w2n(_-_)%w|- _=>rewrite sub_value in Q by exact Le end;pose proof(Ykd n).
eexists _,_;split;[reflexivity|];rewrite sum_value by lia;split;[lia|].
destruct(N.eq_dec(w2n(Ygo w(node+n2w 40)%w))0)as[Zl|Nz].
+right;assert(Zw:Ygo w(node+n2w 40)%w=n2w 0)by(rewrite<-Zl;symmetry;apply n2w_w2n).
split;[rewrite Zw;apply WORD_ADD_0|split;[rewrite Zl in*;cbn[YlE1]in*;unfold YOJ;lia|unfold three_cells;repeat split;assumption]].
+left;lia.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n)by(intro Q;match goal with H:pos<>n|- _=>apply H end;rewrite<-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(Ykd n);rewrite YXE by lia;split;[lia|left;lia].
Qed.
Lemma YlE8(s t:state 64 F)w pos node nibs n r k:mapped s ->YNT s w ->env_is s(walking pos node nibs n) ->w2n pos<=w2n n ->evaluate(YAl,s)=(r,t) ->r<>Some TimeOut ->source_work YF YAl s=Some k ->k<=walk_round(w2n n) /\(r=None ->ordinaryDomain node/\exists pos' node',env_is t(walking pos' node' nibs n) /\w2n pos'<=w2n n/\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos/\k<=YOJ/\three_cells w node node')).
Proof.
intros M W0 E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok YAl s _ _ 0 _ _ _ _ M E W0(YlE7 pos node nibs n w Le)r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try contradiction;try(split;[exact Out|discriminate]); [destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &El&_&Q&D&p' &n' & -> &B)];try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QdZS.
Module QdZT.
Import Base.
Import panLang.
Import panSem.
Import Qa07 QeH QaA.
Import List.
Import ListNotations.
Open Scope N_scope.
  Section Walk.
Context {F X:Type} (charge:prog 64->N) (p:prog 64) (frame:X->state 64 F) (good marked:X->Prop) (terminal edge:N) (progress:X->N).
Local Definition YlE9 x fuel:=set_clock fuel(frame x).
Variable advance:forall x fuel r t k,good x ->evaluate(p,YlE9 x fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(YlE9 x fuel)=Some k ->k+progress x<=terminal \/exists y fuel' h,good y/\ fuel'<fuel/\ evaluate(p,YlE9 y fuel')=(r,t) /\ source_work charge p(YlE9 y fuel')=Some h/\ (k+progress x<=h+progress y \/marked x/\ k+progress x<=edge+h+progress y).
Theorem marked_walk fuel x r t k:good x ->evaluate(p,YlE9 x fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(YlE9 x fuel)=Some k ->exists path:list X,List.NoDup path/\ (forall y,List.In y path ->marked y) /\ k+progress x<=terminal+edge*N.of_nat(List.length path).
Proof.
intros small run ok work.
assert(trace:forall f x h,good x ->evaluate(p,YlE9 x f)=(r,t) ->source_work charge p(YlE9 x f)=Some h ->exists path:list X,List.NoDup path/\ (forall y,List.In y path ->marked y/\ exists n,n<=f/\ evaluate(p,YlE9 y n)=(r,t)) /\ h+progress x<=terminal+edge*N.of_nat(List.length path)).
{ clear x k small run work;induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E ok W)as[stop|(y&f' &j&ys&lt&next&grade&spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path&unique&seen&cost).
destruct spent as[free|[mark paid]].
+exists path;split;[exact unique|split;[|lia]].
intros a prev;destruct(seen a prev)as[m(n&nf&visit)];split;[exact m|exists n;split;[lia|exact visit]].
+exists(x::path);split.
*constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n&nf&again)].
apply ok. eapply(Ya4S p(YlE9 x f)n r t);[cbn;lia|exact E|exact again].
*split.
-- intros a[<-|prev];[split;[exact mark|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[m(n&nf&visit)];split;[exact m|exists n;split;[lia|exact visit]].
-- cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel x k small run work)as(path&unique&seen&cost).
exists path;split;[exact unique|split;[intros y Y;exact(proj1(seen y Y))|exact cost]].
Qed.
End Walk.
  Lemma YlEA {A0 B0:Type} (f1 f2 f3:A0->B0) (path:list A0) (all:list B0):List.NoDup path -> (forall x y,List.In x path ->List.In y path ->f1 x=f1 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f2 x=f2 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f3 x=f3 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f1 x<>f2 y/\ f1 x<>f3 y/\ f2 x<>f3 y) -> (forall x,List.In x path ->List.In(f1 x)all/\ List.In(f2 x)all/\ List.In(f3 x)all) ->3*N.of_nat(List.length path)<=N.of_nat(List.length all).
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
End QdZT.
Module Q87.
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
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ Qbu Qfy QdW QhL Qmz QsF QdIn.
Import IRBackCapDecoderItems QPl QwQ Qab Qmb QKp QdIq.
Import QdZS QdZT.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTp.
Section Walk.
Variable F:Type.
  Definition placed(s:state 64 F)pos node:=YM5 YR5 YOQ(ValWord pos) (ValWord node)s.
Lemma placed_env s pos node nibs n:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is(placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,YM5 in*;cbn[set_var set_locals locals]in U;rewrite !FLOOKUP_UPDATE in U.
cbn[assoc]in A;change YR5 with(strlit "node")in U;change YOQ with(strlit "pos")in U.
destruct(YdD x(strlit "pos"))as[->|P];[destruct(decide _)as[Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(YdD x(strlit "node"))as[->|N0];[destruct(decide _);congruence|].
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
Local Abbreviation loop:=(While YXx YAl).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YF loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YF loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YOJ+4+h/\three_cells W0 node node').
Proof.
intros Le Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YF loop)with 4 in*.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YF loop)with 4 in W.
destruct(eval st YXx)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W;destruct(evaluate(YAl,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaD YF YAl(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(placed_env s pos node nibs n E).
destruct(YlE8 F _ _ W0 pos node nibs n res j M' (YEC F s)E' Le B nt J)as[Cap Next].
rewrite<-YaW,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIT YaIG YAl eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[YkU]in W;destruct(YaD YF loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIN YOQ YAl eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,placed,YM5;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YOQ(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yan YXx u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaW in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YR5)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIR;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YR5(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold placed;rewrite<-YaIP;apply YaIQ;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIK x(dec_clock st)u N0 P0 B).
unfold st,placed,YM5;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition walk_cell i:=YaYG(i/(L+1)).
Definition walk_place i:word 64:=n2w(i mod(L+1)).
Lemma place_small i:w2n(walk_place i)=i mod(L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(Ykd n)as B;unfold wrap in B;pose proof(N.mod_lt i(L+1)ltac:(lia));change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma placed_index(p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<YCp*(L+1) /\walk_cell i=a/\walk_place i=p.
Proof.
intros D Le;destruct(YaYH a D)as(c&Small& ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c)by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p)mod(L+1)=w2n p)by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize YCp L Small Le;intros m l S B;nia.
Qed.
  Definition YlEB:list(word 64*word 64):=List.map(fun i=>(walk_cell i,walk_place i)) (List.map N.of_nat(List.seq 0(N.to_nat(YCp*(L+1))))).
Lemma YlEC:N.of_nat(List.length YlEB)=YCp*(L+1).
Proof. unfold YlEB;rewrite !List.length_map,List.length_seq;apply N2Nat.id. Qed.
Lemma pair_in a p:ordinaryDomain a ->w2n p<=L ->List.In(a,p)YlEB.
Proof.
intros D Le;destruct(placed_index p a D Le)as(i&Small& <- & <-);unfold YlEB;apply List.in_map_iff;exists i;split;[reflexivity|].
apply List.in_map_iff;exists(N.to_nat i);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Definition stays(x:word 64*word 64):Prop:=w2n(snd x)<=L/\exists node',three_cells W0(fst x)node' /\ordinaryDomain node'.
Lemma YlED a:ordinaryDomain a ->2<w2n a.
Proof. intro D;pose proof(YCt a D)as[A _];refine(N.lt_le_trans _ _ _ _ A);vm_compute;reflexivity. Qed.
Lemma YlEE(a b c:word 64):(a+c)%w=(b+c)%w ->a=b.
Proof. intro Eq0;pose proof(f_equal(fun x=>(x-c)%w)Eq0)as Q;cbv beta in Q;rewrite !WORD_ADD_SUB in Q;exact Q. Qed.
Lemma YlEF path:List.NoDup path ->(forall x,List.In x path ->stays x) ->3*N.of_nat(List.length path)<=YCp*(L+1).
Proof.
intros U St;rewrite<-YlEC.
apply(YlEA(fun x=>x) (fun x=>((fst x+n2w 40)%w,snd x)) (fun x=>((fst x+n2w 48)%w,snd x)));[exact U|..].
- intros x y _ _ Eq0;exact Eq0.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply YlEE in Ea;congruence.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply YlEE in Ea;congruence.
- intros x y X Y;destruct(St x X)as[_(x' & (_&_&_&X1&X2&X3) &Dx)],(St y Y)as[_(y' & (_&_&_&Y1&Y2&Y3) &Dy)].
pose proof(YlED _ Dx)as Gx;pose proof(YlED _ Dy)as Gy.
repeat split;intro Eq0;assert(Ea:=f_equal fst Eq0);cbn[fst]in Ea.
+rewrite Ea,Y2 in X1;apply(f_equal(@w2n 64))in X1;discriminate X1.
+rewrite Ea,Y3 in X1;subst y';change(w2n(n2w 2:word 64))with 2 in Gy;lia.
+rewrite Ea,Y3 in X2;subst y';change(w2n(n2w 0:word 64))with 0 in Gy;lia.
- intros[a p]X;destruct(St _ X)as[Lp(x' & (D1&D2&D3&_) &_)];cbn[fst snd]in*;repeat split;apply pair_in;assumption.
Qed.
Definition loop_total:N:=2*(8+P)+1000*L+(YOJ+4)*(YCp*(L+1)/3).
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YF loop(set_clock f(placed s pos node))=Some k ->k<=loop_total.
Proof.
intros Le Run Nt W.
destruct(marked_walk YF loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L)stays(2*(8+P)+1000*L) (YOJ+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact Le|exact Run|exact Nt|exact W|].
- clear -M E;intros[nd ps]g o v h Fits Run Nt W;unfold QdZT.YlE9 in*;cbn[fst snd]in*.
destruct(loop_step ps nd g o v h Fits Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lt&Run' &W' &Pay)];[left;lia|].
destruct Pay as[Pay|(-> &Pay&T)].
+right;exists(node',pos'),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|left;lia]]]].
+destruct(classic(ordinaryDomain node'))as[D'|Out].
*right;exists(node',ps),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|right;split;[split;[exact Fits|exists node';split;assumption]|lia]]]]].
*left;destruct(loop_step ps node' g' o v h' Le' Run' Nt W')as[B|(D2&_)];[unfold walk_round,YOJ in*;lia|].
exfalso;apply Out;exact D2.
- pose proof(YlEF path Un St)as Third;cbn[snd]in Cost;unfold loop_total.
assert(N.of_nat(List.length path)<=YCp*(L+1)/3)by(apply N.div_le_lower_bound;lia).
assert((YOJ+4)*N.of_nat(List.length path)<=(YOJ+4)*(YCp*(L+1)/3))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
  Definition walk_total(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YOJ+4)*(YCp*(L+1)/3)).
Theorem trie_walk_work(s:state 64 F)nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->Ya s(strlit "nlen")n ->w2n n<=L ->Qb5.Ybr s(Yh guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YOQ One(panLang.Const(n2w 0)) (Seq(While YXx YAl) (panLang.Return YaIW)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YOJ+4)*(YCp*(w2n n+1)/3)).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YOJ+4)*(YCp*(L+1)/3)).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.div_le_mono;[discriminate|apply N.mul_le_mono_l,N.add_le_mono_r;exact Le]. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YOJ+4)*(YCp*(L+1)/3));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIW))).
eapply YpU;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIX;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YOQ(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(YdD x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];congruence|].
destruct(YdD x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP(locals st)YR5)as[[[node]|fs|nm fs]|]eqn:NN.
2-4:assert(off:Yan YXx st=false)by(apply YaIR;unfold Ya;intros w Hw;rewrite NN in Hw;discriminate Hw);rewrite YaW in J;cbn[work_layer]in J;rewrite off in J;change(Some(4+0)=Some j)in J;apply some_eq in J;subst j;unfold total;clear;generalize(walk_round(w2n n)) (1000*w2n n) ((YOJ+4)*(YCp*(w2n n+1)/3));intros a b c;lia.
assert(Init:st=set_clock(clock st) (placed st(n2w 0)node)).
{ unfold placed;rewrite<-YaIP;apply YaIQ;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env(n2w 0)node(clock st)res mid j ltac:(apply N.le_0_l)run nt J).
Qed.
  Definition walk_spec:spec:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>walk_total(w2n n)|_=>0 end) (fun _ _=>True).
Lemma walk_decl:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F(strlit "trie_walk")walk_spec.
Proof.
apply Yhrx.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as<- <- <-.
destruct vs as[|a[|b[|c[|? ?]]]];try discriminate Sh;cbn[List.map snd]in Sh.
destruct c as[[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s(entry_env[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n(w2n n)M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold Ya;rewrite Ls;apply list_env;reflexivity.
Qed.
  Definition YlEG:N:=7000.
Definition YlEH:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=YlEG ->kx k) /\forall v w' k,k<=YlEG ->kr v w' k|_=>False end.
Definition splitting(b0:N) (a n c:word 64) (l:env) (_:world) (k:N):Prop:=exists i,l=[(strlit "i",ValWord i);(strlit "key",ValWord a);(strlit "n",ValWord n);(strlit "out",ValWord c)] /\w2n i<=w2n n/\k<=b0+200*w2n i.
Lemma nib_ok:@spec_ok F(strlit "key_to_nibbles")YlEH.
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
apply(body_ok F[]60 _ _ _ _ _(specs_nil)D eq_refl);intros vs w kx kr Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try discriminate Sh;try contradiction;destruct a as[[a]|?|? ?];try discriminate Sh;destruct c as[[c]|?|? ?];try discriminate Sh;destruct H as(Le&Hx&Hr).
unfold guestFn_key_to_nibbles;open_step;walk;try solve[apply Hx;unfold after,YlEG;lia].
apply(Ye0(splitting 60 a n c)).
{ exists(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;unfold after;split;[apply N.le_0_l|lia]. }
intros l u k(i& -> &Li&Lk);reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlEG;lia].
all:try(apply(Ye0(splitting 80 a n c));[eexists;split;[reflexivity|split;[exact Li|unfold after;lia]]|]).
all:try match goal with|- goes _ _ _ _ _ _ _ _ _ _=>intros l' u' k' (i' & -> &Li' &Lk');reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlEG;lia|apply Hr;unfold YlEG;lia]end.
all:try(intros l' u' k' (i' & -> &Li' &Lk');reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlEG;lia|apply Hr;unfold YlEG;lia]).
all:pose proof(Ykd n).
- assert(S4:w2n(i+n2w 4)%w=w2n i+4)by(apply YXE;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S4 in*;split;lia].
- assert(S1:w2n(i'+n2w 1)%w=w2n i'+1)by(apply YXE;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S1;split;lia].
Qed.
Definition lookup_table:specs:=[(strlit "key_to_nibbles",YlEH);(strlit "trie_walk",walk_spec)].
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=Eval vm_compute in walk64+7100.
Theorem trie_lookup_work:@Yb9 F YF(Yh guestFn_trie_lookup)trie_lookup_price.
Proof.
refine(YqD F lookup_table 30 _[strlit "root";strlit "key_hash32"]_ _ _).
{ apply specs_cons;[exact nib_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,YlEH,walk_spec;open_step;walk.
all:unfold after in*.
all:try match goal with H:_<=walk_total(w2n(n2w 64)) |- _=>rewrite(Y1y 64 ltac:(reflexivity))in H;change(walk_total 64)with walk64 in H end.
all:unfold trie_lookup_price,walk64,YlEG in*;first[lia|vm_compute;discriminate].
Qed.
End Walk.
Eval vm_compute in(walk_total 64,trie_lookup_price).
End Q87.
