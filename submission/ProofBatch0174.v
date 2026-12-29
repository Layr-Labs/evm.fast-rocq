From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0001 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0068 ProofBatch0154 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0020 ProofBatch0042 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0038 ProofBatch0013 ProofBatch0003 ProofBatch0076 ProofBatch0155 ProofBatch0120 ProofBatch0119 ProofBatch0156 ProofBatch0035 ProofBatch0060 ProofBatch0158 ProofBatch0172 ProofBatch0053 ProofBatch0173 ProofBatch0170 ProofBatch0028 ProofBatch0012 ProofBatch0040 ProofBatch0021 ProofBatch0029 ProofBatch0025 ProofBatch0034 ProofBatch0070 ProofBatch0039 ProofBatch0047 ProofBatch0061 ProofBatch0049 ProofBatch0075 ProofBatch0149 ProofBatch0015 ProofBatch0063 ProofBatch0022 ProofBatch0045 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0150 ProofBatch0159 ProofBatch0160 ProofBatch0163 ProofBatch0083 ProofBatch0036 ProofBatch0059 ProofBatch0054 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0051 ProofBatch0085 ProofBatch0067 ProofBatch0112 ProofBatch0105 ProofBatch0093 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0134 ProofBatch0115 ProofBatch0126 ProofBatch0130 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0138 ProofBatch0139 ProofBatch0103 ProofBatch0073 ProofBatch0077 ProofBatch0055 ProofBatch0131 ProofBatch0129 ProofBatch0125 ProofBatch0113 ProofBatch0046 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0071 ProofBatch0037 ProofBatch0050 ProofBatch0091 ProofBatch0132 ProofBatch0089 ProofBatch0140 ProofBatch0118 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0127 ProofBatch0124 ProofBatch0097 ProofBatch0116 ProofBatch0133 ProofBatch0106 ProofBatch0087 ProofBatch0135 ProofBatch0142 ProofBatch0094 ProofBatch0009 ProofBatch0066 ProofBatch0058 ProofBatch0030 ProofBatch0148 ProofBatch0064 ProofBatch0031 ProofBatch0151 ProofBatch0164 ProofBatch0157 ProofBatch0171 ProofBatch0161 ProofBatch0162 ProofBatch0033 ProofBatch0165 ProofBatch0169 ProofBatch0144 ProofBatch0146 ProofBatch0117 ProofBatch0084 ProofBatch0099 ProofBatch0086 ProofBatch0101 ProofBatch0128 ProofBatch0100 ProofBatch0122 ProofBatch0121 ProofBatch0147 ProofBatch0109 ProofBatch0136.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Lia Classical_Prop Relations ZArith List.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE Require Parameters.

Module QdwB.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
 
Import Qfp.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->
forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=b+C*room s.
Lemma paid_dec root(start:state 64 F)key sh e q n:finish_paid root start q n ->finish_paid root start(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Yb7 C root start p a ->finish_paid root start q b ->finish_paid root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
pose proof(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End QdwB.

Module QdwC.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh Qdu8 QdNY.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else ordinary c p
|_=>ordinary c p end.

Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
|O,_=>Some last_price
|Datatypes.S j,Seq(While _ _)q=>YjB 1(Yp7(Some b)(pool c a b d j q))
|Datatypes.S j,Seq l q=>YjB 1(Yp7(item c a d l)(pool c a b d j q))
|Datatypes.S j,Dec _ _ _ q=>YjB(YI p)(pool c a b d j q)
|_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 QG.entry_call start YyY bloom_call_price.
Hypothesis Calls:YanT QG.entry_call start c.
Hypothesis Sys:Yb7 C QG.entry_call start YsD a.
Hypothesis Req:Yb7 C QG.entry_call start request_program d.
Hypothesis Tx:Yb7 C QG.entry_call start Yek b.
Definition enough p v:=forall n,v=Some n ->Yb7 C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YzW;[exact Fl|exact(Ylq6 start c M Bloom Calls p n Q)].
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
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YsD,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->QdwB.finish_paid C QG.entry_call start p n.
Hypothesis Done:QdwB.finish_paid C QG.entry_call start Qdoo.YFZ last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(YjB 1(Yp7 x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(QdwB.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(QdwB.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yek q)(pool c a b d(Datatypes.S j) (Seq Yek q)).
Proof. intro Q;refine(seq_ok Yek q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qdoo.YFZ(pool c a b d O Qdoo.YFZ).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaV(pool c a b d 15%nat YaV).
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
End QdwC.

Module QdwD.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae Qdtf QahO Qav Qdtv Qdtw.
Theorem ridge_return_budget {F} root(start:state 64 F)b last limit(origin:state 64 F):(forall s,reached root start ridge s->blocks s<=limit) ->Ylpn QG.entry_call origin b ->(forall s,reached root start ridge s->Y8 s/\YdZp origin s/\ reached QG.entry_call origin ridge s)->Yb2 root start Yin last ->
let g:=fst Yamp in let c:=YI(While g Yin)in
Yb2 root start(While g Yin) (last+c+(c+b)*(1+limit)).
Proof.
intros Cap Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YI g Yin(fun st k=>mapped st/\ reached root start(While g Yin)st/\ k=rank st)b last);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yin(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YEd Yin eq_refl _ _ B).

- destruct(Limit st At)as[Arena[Live Global]];split;[intros j;exact(Cheap st u v j Global Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlpT origin st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
pose proof(Cap _ Reached);unfold rank,balance;lia.
Qed.
End QdwD.

Module QdwE.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi Qdtg QahO Qav Qdoi Qdoh Qdtw QdwD.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(YZ9 update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b last:
forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->Ylpn QG.entry_call origin b ->
(forall s,reached root start ridge s->Y8 s/\YdZp origin s/\ reached QG.entry_call origin ridge s)->Yb2 root start Yin last ->
reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros origin Cap Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last limit origin Cap Cheap Lim Row).
Qed.
Local Opaque Yin YZ9 ridge_extra Yams guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:
forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->Ylpn QG.entry_call origin cheap ->
(forall s,reached root start ridge s->Y8 s/\YdZp origin s/\ reached QG.entry_call origin ridge s)->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros origin Cap Cheap Lim U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(ridge_extra cheap(340+update))(YZ9 update digest)Env);
[apply(ridge_loop _ _ _ _ origin Cap);[exact Cheap|exact Lim|];exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(ridge_reflects update digest cheap)].
Qed.


End VariableRoom.
End QdwE.

Module QdwF.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB Qdoe QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau Qde Qcn Qfm Qdoh QdtQ QdtR Qdoi QdtS QdtU QdtV QaRv QdtW QdtX QdtY Qdtc Qdtb Qab QVf Qka Qaa Qdtd Qdth Qdte Qdtt Qdtu Qdtx QdwE Qdoo Qfp Qgk Qdog Qb0.
Definition YluW:=Eval vm_compute in row_fee YlpR.
Print YluW.
Definition YluX limit:=ridge_work limit set_price root_price YluW.
Definition YluY {F}(start:state 64 F):=forall s,reached QG.entry_call start YFZ s ->
mapped s ->has_heap s ->
Yb2 YFZ s(Yh guestFn_build_mpt_indexed) (YluX((Qgk.room s+6)/8)).
Theorem YluZ:covered_starts(fun _ _ s0 k=>YluY(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _ Yc3 live_inputs)) (YaA _ _ Ylpl(YaA _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R)s At Map H.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(Un&P).
refine(QdwE.ridge_trie_budget _ _ _ set_price root_price YluW(set_clock k s0) (fun t=>tail_blocks s t Map H)_ _ _ _).
- exact(Ylpo _ _ M B(Ylpm _ _ _ _ _ D Setter)).
- intros st Site;pose proof(Yn _ _ _ _ _ _ At Site)as Full.
exact(conj(YliE _ _ 0 M B Un P(N.le_0_l _)Full)(conj(Live st Full)Full)).
- intros st r t j Site;exact(U st r t j(Yn _ _ _ _ _ _ At Site)).
- intros st r t j Site;exact(R st r t j(Yn _ _ _ _ _ _ At Site)).
Qed.
End QdwF.

Module QdwG.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ykz "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiK=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiK.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Yb2 QG.entry_call start YaV n ->
region_quote(from_beacon n)silent block_known YiK=Some k ->Yb2 QG.entry_call start YiK k.
Proof.
intros R Q;refine(Y5W(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiK k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfi QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YUJ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=YI YyY+180000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YDv p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Yb2 root start YyY new_bloom_price ->
YanT root start cost ->forall p n,
region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y5W cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDv q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc5 YDv _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdwG.

Module QdwH.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ykz "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiK=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiK.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Yb2 QG.entry_call start YaV n ->
region_quote(from_beacon n)silent block_known YiK=Some k ->Yb2 QG.entry_call start YiK k.
Proof.
intros R Q;refine(Y5W(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiK k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfi QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YUJ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=YI YyY+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YDv p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Yb2 root start YyY new_bloom_price ->
YanT root start cost ->forall p n,
region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y5W cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDv q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc5 YDv _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdwH.

Module QdwI.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS8 Qt3 QFQ Qa1 Qay Qa0 Qds QaS9 QdAe.
Definition Ylua {F}(s:state 64 F):=exists i,Ya s(strlit "i")i/\ forall n,Ya s(strlit "len")n ->w2n i<=w2n n.
Lemma Ylub {F}(s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "len")n ->
eval s Ycco=Some(ValWord(if w2n n<? w2n(i+n2w 64)%w then n2w 0 else n2w 1)).
Proof.
intros I N;unfold Ycco;cbn[eval loc];rewrite(Ybd _ _ _ _ I),N.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n;destruct(_<? _);reflexivity.
Qed.
Lemma Yluc {F}(s t:state 64 F):Ya s(strlit "i")(n2w 0) ->
evaluate(Yccp,s)=(None,t) ->exists i,Ya t(strlit "i")i/\ forall n,Ya t(strlit "len")n ->w2n i<=w2n n<w2n i+64.
Proof.
intros Z Run.
assert(V:Ylua s)by(exists(n2w 0);split;[exact Z|intros;apply N.le_0_l]).
assert(Step:forall(x y:state 64 F)w,Ylua x ->eval x Ycco=Some(ValWord w) ->w<>n2w 0 ->evaluate(YVf,dec_clock x)=(None,y) ->Ylua y).
{ intros x y w(i&I&Le)G NZ Row.
destruct(Ya4 _ _ _ _ Row)as(v&Call&Inc).
pose proof(YhE _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")i)by(unfold Ya;rewrite L;exact I).
destruct(YcX _ _ _ _ Inc)as(z&Add& ->).
rewrite(Ybd _ _ _ _ Iv)in Add;injection Add as<-.
exists(i+n2w 64)%w;split;[reflexivity|]. intros n N.
unfold Ya in N;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE,L in N.
change(Ya x(strlit "len")n)in N.
rewrite(Ylub _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[injection G as<-;contradiction|lia].
}
destruct(QdAe.while_exit Ylua Ycco YVf eq_refl(fun x H=>H)Step s t V Run)as((i&I&Le)&G).
- exists i;split;[exact I|]. intros n N;split;[auto|].
rewrite(Ylub _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[|discriminate G].
rewrite<-(n2w_w2n i),word_add_n2w,w2n_n2w in H.
eapply N.lt_le_trans;[exact H|apply N.mod_le;discriminate].
Qed.
End QdwI.

Module QdwJ.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a QEA Qdsb QK9 QkL QmM QdZy.

Import QtP Qpw.
Definition Ylud:state2:=List.fold_left(take[]) [Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)]] (sharp_table|+ (strlit "sha256_finish",417),[]).
Definition Ylue:=match YaOZ with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yluf:renv:=[(strlit "rem",(0,63))].
Definition Ylug:=QdZy.all_price trial_text Ylud 100 Ylue Yluf.
Lemma Yluh F:good F Ylud.
Proof.
unfold Ylud;apply(plan_good F[] (List.Forall_nil _));split;[|constructor].
apply YIE;[exact(YkVD F)|].
intros ps p sh D;exact(Qdsb.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition Ylui:N:=31726.
Theorem Yluj {F}(s:state 64 F):mapped s ->knows s Yluf ->forall r t k,evaluate(Ylue,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Ylue s=Some k ->k<=Ylui.
Proof.
intros M K r t k E Nt W.
assert(Q:match Ylug with Some o=>rc o=?Ylui|None=>false end=true)by(vm_compute;reflexivity).
unfold Ylug,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F _ _(proj1(Yluh F)) (proj2(Yluh F)))
(QdZy.all_loops_ok F trial_text 100 _ _(trial_text_ok F) (proj1(Yluh F)) (proj2(Yluh F)))M K H r t k E Nt W)).
Qed.
End QdwJ.

Module QdwK.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QQi QdU Qa1w QmO Qc9 QxH QpD Qc7 QBr QtP QdwI QdwJ QhI QkL QdLe Qdsb QaS9.
Local Opaque evaluate Yi source_work.
Definition Yluk:exp 64:=Op asm.Sub[Var Local(strlit "len");Var Local(strlit "i")].
Lemma Ylul {F}(s t:state 64 F)v:Ya s(strlit "i")(n2w 0) ->
evaluate(Yccp,s)=(None,t) ->eval t Yluk=Some v ->
knows(set_var(strlit "rem")v t)Yluf.
Proof.
intros Z Run E.
destruct(Yluc _ _ Z Run)as(i&I&Q).
unfold Yluk in E;cbn[eval extra.OPT_MMAP]in E;rewrite I in E.
destruct(FLOOKUP(locals t)(strlit "len"))as[[[n]| |]|]eqn:N;try discriminate E.
specialize(Q n N);injection E as<-.
intros x a u A U;cbn[Yluf rassoc]in A.
destruct(YeO x(strlit "rem"))as[->|];[|discriminate A].
injection A as<-;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U.
change(Some(ValWord(n-i)%w)=Some u)in U;injection U as<-.
change(0<=w2n(n-i)%w<=63);rewrite YkWO by lia;lia.
Qed.
Definition Ylum:=YaOb 52 sha_loop_work(4+Ylui).
Theorem Ylun F:@Ycm F YI Y35 Ylum.
Proof.
intros s r t k M E G W.

revert r t k E G W.
change(Qc9.YbL s(Seq YaOY(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq Yccp YaOZ))) (YaOb 52 sha_loop_work(4+Ylui))).
refine(YsB s _ _ 52 _(fun r t k=>Ye6 _ YaOP YaOY 52(f_equal fst checked_sha_sides)s r t k M)_).
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
intros r t k E ok W;refine(YqP _ _ _ _ _ _ _ _ _ _ E ok W).
intros v[= <-]vt vr vk;revert vr vt vk;set(entry:=set_var(strlit "i") (ValWord(n2w 0))u).
refine(YsB entry Yccp YaOZ sha_loop_work(4+Ylui) (fun r t k=>sha_loop_fine F entry r t k Mu)_).
intros z Loop;pose proof(YQ _ _ _ _ Loop Mu)as Mz.
change(Qc9.YbL z(Dec(strlit "rem")One Yluk Ylue) (4+Ylui)).
intros r' t' k' E' G' W';refine(YqP _ _ _ _ _ _ _ _ _ _ E' G' W').
intros x X tx rx j;exact(Yluj(set_var(strlit "rem")x z)Mz(Ylul entry z x eq_refl Loop X)rx tx j).
Qed.
End QdwK.

Module QdwL.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qdsa QEA QnN QdLF Qa0 QFQ.
 
Import Qdsb QdwK.
Definition sha_price:N:=Eval vm_compute in Ylum.
Definition requests_table:specs:=[(strlit "heap_mark",Ygo 2);(strlit "heap_release",Ygo 5);(strlit "alloc",Ygo 84);(strlit "sha256",Ygo sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkPp);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(Yy1 F _ _ _ _ _ sha_decl(Ylun F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y7k _ _ In)as Top;unfold Yi7 in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YkPP p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Ycm F YI(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(Ytw F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with
| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Yfk(slice_state z y o c m b))
| |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>
apply(Yfk(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y7k _ _ In)as Top;unfold Yi7 in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.


Eval vm_compute in(Qdsb.requests_hash_price,requests_hash_price).
End QdwL.

Module QdwM.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh QaB.

Import Qaa QdwH.

Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some QdwL.requests_hash_price else QdNw.block_known f.
Lemma block_known_sound F:@Yds F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdNw.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdLL.requests_decl in D;injection D as _<- _;exact(QdwL.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))YanI then Some(0,[f])else option_map Y10(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanI then Some(cost f)else block_known f.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Yb2 root start YyY new_bloom_price ->
YanT root start cost ->forall p n,
region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y5W cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDv q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc5 YDv _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdwM.

Module QdwN.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ykz "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiK=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiK.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Yb2 QG.entry_call start YaV n ->
region_quote(from_beacon n)silent block_known YiK=Some k ->Yb2 QG.entry_call start YiK k.
Proof.
intros R Q;refine(Y5W(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiK k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfi QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YUJ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Yb2 root start YyY bloom_call_price ->
YanT root start cost ->forall p n,
region_quote bloom_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y5W bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDv q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc5 YDv _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdwN.

Module QdwO.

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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qdoo Qdu8 Qaa Qfp Qgk Qdoe Qdon QdwF.

Definition Yluo:=strlit "build_mpt_indexed".
Definition Ylup(c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=Yluo)then n else if bool_decide(x=strlit "compute_state_root")then m else c x.

Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 root start YyY bloom_call_price.
Hypothesis Calls:YanT root start c.
Hypothesis Tails:QdwF.YluY start.
Hypothesis Z:forall s,reached root start YFZ s->mapped s->has_heap s->Yb2 YFZ s(Yh guestFn_compute_state_root)(QdpB.YlkN s).
Lemma Yluq s:reached root start YFZ s ->forall p n,
Yb2 root start p n ->Yb2 YFZ s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k(Yn _ _ _ _ _ _ At Site)). Qed.
Definition YaIg(s:state 64 HostMemory.HostMemory):=Ylup c(YluX((room s+6)/8)) (QdpB.YlkN s).
Lemma local_calls s:reached root start YFZ s ->mapped s ->has_heap s ->
YanT YFZ s(YaIg s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold YaIg,Ylup.
destruct(bool_decide(f=Yluo))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP Yi Yluo=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _.
exact(Tails s Site Map Heap).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _;exact(Z s Site Map Heap).
+exact(Yluq s Site _ _(Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End QdwO.

Module QdwP.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae Qdl QU QdY QTv Qdon.
Definition Ylur {F}(s:state 64 F)limit:=forall n,Ya s(strlit "n")n ->w2n n<=limit.
Theorem Ylus {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->Ylur s limit)->Yb2 root start Yin b ->
let g:=fst Yamp in let c:=YI(While g Yin)in
Yb2 root start(While g Yin) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+(limit-Ya0G st(strlit "i"))).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yin(fun st k=>mapped st/\ reached root start(While g Yin)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yin(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEd Yin eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
change(eval st(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord v))in G.
destruct(lower_true _ _ _ _ G nz)as(i&n&I&Nn&Less).
pose proof(Limit st At n Nn)as Hi.
pose proof(YhS(strlit "i")Yin 1 eq_refl(dec_clock st)i I)as Next.
rewrite B in Next.
unfold rank;rewrite(Ya0I _ _ _ I),(Ya0I _ _ _ Next).
unfold word_add;rewrite !w2n_n2w.
pose proof(w2n_lt n)as Fit.
change(dimword 64)with 18446744073709551616 in*.
rewrite(N.mod_small 1)by lia;rewrite N.mod_small by lia;lia. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;lia.
Qed.
End QdwP.

Module QdwQ.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi Qdom Qdoi Qdoh Qdon QdwP.
Section VariableRoom.
Variable limit:N.
Lemma Ylut {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->Ylur s limit)->Yb2 root start Yin b ->
reached_loops root start(ridge_extra limit b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(Ylus root start limit b Lim Row).
Qed.

Theorem Yluu {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->Ylur s limit)->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(ridge_work limit update digest).
Proof.
intros Lim U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(ridge_extra limit(340+update))(YZ9 update digest)Env);
[apply Ylut;[exact Lim|];exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(ridge_reflects limit update digest)].
Qed.


End VariableRoom.
End QdwQ.

Module QdwR.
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
Import QbU Qao QN QT QJ Qaf Qax Q4A QjD Qa2 QaF QQO QdZ QdwP QdwQ Qdoi QU QQ Qdon.
Open Scope N_scope.

Import Qdoo.
Definition Yluv(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[_;Var Local k;_]=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(k=strlit "ntx")
|_=>false end.
Definition Yluw(f:mlstring):=negb(existsb(fun g=>bool_decide(f=g))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]).
Example counted_scope:
forallb(YaG Yluv Yluw)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yluw)(functions guestAst)=true/\excludes_site(fun _=>false)Yluw YFZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ylux {F}(s:state 64 F):=forall w,Ya s(strlit "ntx")w ->w2n w<=8279.
Lemma counted_path {F}(s t:state 64 F)q:
code s=Yi ->Ylux s ->reached YFZ s q t ->Yluv q=true ->Ylux t.
Proof.
intros C Bound Site Mark n Word.
destruct counted_scope as(M&A&B).
pose proof(YMG _ _ _ _ _ _ M A B C Site Mark)as L.
pose proof(YiH(strlit "ntx")YFZ s q t eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
End QdwR.

Module QdwS.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QdRT.
Definition Yluy:list(exp 64):=[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)]);panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)]);loc "rqh"].
Definition Y6G:prog 64:=discard "compute_requests_hash" Yluy.
Definition Yluz(p:prog 64):=match p with panLang.Call(Some(None,None))f(panLang.Load _ _::_)=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Lemma Ylv0:YeZ Yluz QG.entry_call=[Y6G].
Proof. vm_compute;reflexivity. Qed.
Example call_after_tail:forallb(cut_entry tail_mark Yluz anywhere)(functions guestAst)=true/\
Ye7 tail_mark Yluz anywhere QG.entry_call=true/\Ye7 tail_mark Yluz anywhere Y6G=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_marks:forallb(YaG allocation_mark tail_member)(functions guestAst)=true/\
forallb(YaG Yluz tail_member)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_after_allocation:forallb(cut_entry allocation_mark Yluz within)(functions guestAst)=true/\
Ye7 allocation_mark Yluz within Yfp=true/\Ye7 allocation_mark Yluz within Y6G=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylv1(start s:S):mapped start ->reached QG.entry_call start Y6G s ->
exists b last e,reached QG.entry_call start YaV b/\reached YaV b Yfp last/\
lreach Yfp last YA0 e/\lreach YA0 e Y6G s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct call_after_tail as(T1&I1&O1).
destruct(Yfm _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc5 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfm _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc5 YIh _ _ _ _ C R2 Mark2)as Z2;rewrite Yl0m in Z2;destruct Z2 as[<-|[]].
pose proof(YP _ _ C _ _ R1)as Cl.
destruct call_after_allocation as(T3&I3&O3).
destruct(Yfm _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc5 allocation_mark _ _ _ _ C(Yn _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl0n in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&Inner);destruct tail_marks as(Alloc&Bloom).
exists b,last,e;split;[exact R2|split;[exact S2|split]].
- exact(YMG allocation_mark tail_member _ _ _ _ Alloc Closed Root Cl R3 Mark3).
- exact(YMG Yluz tail_member _ _ _ _ Bloom Closed Inner(YP _ _ Cl _ _ R3)S3 ltac:(vm_compute;reflexivity)).
Qed.
End QdwS.

Module QdwT.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a QEA Qdsb QK9 QkL QmM QdZy.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition eight:renv:=[(strlit "n",(0,8))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdZy.all_price trial_text(request_map,[])100 req_body eight.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Yds F(YaX request_map).
Proof.
apply YIE;[exact(YkVD F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdsb.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem Ylv2 {F}(s:state 64 F):mapped s ->knows s eight ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _))
(QdZy.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.


Print req_limit.
End QdwT.

Module QdwU.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QarF QPW.












Import Qaf Qcm QbH QbC QkB QEX QgC Qw6 Qa4 QaF Qcx Qix Qap QbB Qce QaY Qpj QlB QcIA Qcy.




Import QZL QXw QsB Qaei Qaer Qao QU Qac Qaem Qaeu Qaev QBy Qaex Qaez.


Import Qaeq QafH QafL.


Import QahR Qq3 QGh QiW QnV QBK QaJS.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5.

Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk QafG QmB Qaee Qaef Qaey QwL QeM QeO QJm Qfm QiJ Qlh Qyv QaM QvD Qaa Qa2 QahP Qag9 QagA QdRT Qcq4 Qcpt Qcps Qcb QdMp QdRU QdRb QdRg QdRh QaE Qat.

Local Opaque evaluate Yi guestAst source_work.
Import QdwT QdwS QdRi QkL.
Definition hash_price:=QdwT.req_limit.
Lemma Ylv3:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(QdwT.req_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Y6G/\u=s) \/
exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")Yluy p ls rt/\u=set_locals ls(dec_clock s).
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "compute_requests_hash")then Some hash_price else None.
Definition Ylv4:N:=YI Y6G+hash_price.
Lemma call_quote:QbS.normal_quote_using(fun _ _=>None)hash_only Y6G=Some Ylv4.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylv5(s:S):
(forall p ls rt,QJ.entry_call s(strlit "compute_requests_hash")Yluy p ls rt ->
Qc9.YbL(set_locals ls(dec_clock s))p hash_price) ->mapped s ->Qc9.YbL s Y6G Ylv4.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN5(at_call s)Yluz _(fun _ _=>None)hash_only _ Y6G Ylv4 _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Y6G,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof Ylv3 as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold hash_only in Q;destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Eq;[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
apply bool_decide_spec in Eq;subst f;rewrite Ylv3 in D;discriminate D.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.

Theorem hash_entry(s:S)bo idx:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yj s bo 64=panSem.Word idx ->w2n idx<=8 ->
Qc9.YbL s Y6G Ylv4.
Proof.
intros M Bo Cell Small;apply Ylv5;[|exact M].
intros p ls rt(vs&Vals&Look&_).
assert(Ad:eval s(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])=Some(ValWord(bo+n2w 64)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bo;reflexivity. }
cbn[Yluy extra.OPT_MMAP]in Vals.
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)])))as[x|]eqn:A;[|discriminate Vals].
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])))as[y|]eqn:Ld;[|discriminate Vals].
destruct(eval s(loc "rqh"))as[o|]eqn:O;[|discriminate Vals].
rewrite(loaded_value s _ _ _ y Ad Cell Ld)in Vals;injection Vals as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ylv3 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch goal with|- Qc9.YbL ?en _ _=>refine(QdwT.Ylv2 en M _)end.
intros name a u;cbn[eight rassoc];destruct(QhI.YeO name(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord idx:panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n idx/\ w2n idx<=8);lia.
Qed.
End QdwU.

Module QdwV.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ.
Lemma Ylv6 {F} f args a(s:state 64 F) :
mapped s ->
(forall body ls rt,entry_call s f args body ls rt ->YbL(set_locals ls(dec_clock s))body a) ->
YbL s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M call r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(call body ls ret Entry)as paid;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;injection W as<-;lia.
Qed.
End QdwV.

Module QdwW.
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
Import QbU Qao QN QT QJ Qaf Qax Q4A QjD Qa2 QaF QQO QdZ QdwP QdwQ Qdoi QU QQ Qdon.
Open Scope N_scope.
Local Definition tree:=Yh guestFn_build_mpt_indexed.
Definition Ylv7:=Eval vm_compute in grow_preparation 16(source_callees tree).
Definition Ylv8:=Ydr Ylv7.
Example tree_scope:
forallb(YaG YliD Ylv8)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Ylv8)(functions guestAst)=true/\excludes_site(fun _=>false)Ylv8 tree=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylv9 {F}(en u:state 64 F)limit:
code en=Yi ->Ylur en limit ->reached tree en ridge u ->Ylur u limit.
Proof.
intros C Bound Site n Word.
destruct tree_scope as(M&A&B).
pose proof(YMG _ _ _ _ _ _ M A B C Site eq_refl)as L.
pose proof(YiH(strlit "n")tree en ridge u eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
Theorem YlvA {F}(en:state 64 F)limit update digest:
mapped en ->Ylur en limit ->
Yb2 tree en(Yh guestFn_mpt_set)update ->
Yb2 tree en(Yh guestFn_mpt_root)digest ->
Yb2 tree en tree(ridge_work limit update digest).
Proof.
intros M Bound;apply Yluu;intros u;exact(Ylv9 en u limit(proj1 M)Bound).
Qed.
End QdwW.

Module QdwX.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafv QPT QgJ Qaf QN QT QJ QU Qel Qay Qdb QaRs Qad QaO QG QQ Qcn Qde Qau Qam Qa1 Qan Qaj Qai QPt Qao Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafw.

Import Qaa QdwV QdwW QdwP Qdon Qat Qc9.
Local Lemma YlvB {A B}(f:A->option B)x y z vs:
OPT_MMAP f[x;y;z]=Some vs ->exists a b c,vs=[a;b;c] /\f y=Some b.
Proof.
cbn[OPT_MMAP];destruct(f x),(f y),(f z);try discriminate;intros[= <-];eauto 8.
Qed.
Definition YlvC(x z:exp 64):=panLang.Call(Some(None,None)) (strlit "build_mpt_indexed") [x;Var Local(strlit "ntx");z].
Theorem counted_call {F} root(start s:state 64 F)x z limit update digest:
reached root start(YlvC x z)s ->mapped s ->
(forall w,Ya s(strlit "ntx")w ->w2n w<=limit) ->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
YbL s(YlvC x z) (YI(YlvC x z)+ridge_work limit update digest).
Proof.
intros Site Map Small U R.
apply Ylv6;[exact Map|].
intros body ls rt Entry.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))as At.
destruct Entry as(vs&A&Look&Clock).
destruct(YlvB _ _ _ _ _ A)as(a&b&c& -> &Ntx).
destruct(YdU4 s _ _ _ _ _ _ _ _(proj1 Map)QPt.builder_decl Look)as(-> & -> & ->).
lazymatch type of At with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Sz:Ylur en limit).
{ intros n Word;unfold en,Ya in Word;cbn[set_locals locals list.ZIP list.MAP List.map]in Word.
rewrite FLOOKUP_FUPDATE_LIST in Word;apply Small;unfold Ya;change(FLOOKUP(locals s)(strlit "ntx")=Some b)in Ntx;rewrite Ntx;exact Word. }
intros r t j;refine(YlvA en limit update digest Map Sz _ _ en r t j(reached_root _ _)Map).
- intros u o v k P;exact(U u o v k(Yn _ _ _ _ _ _ At P)).
- intros u o v k P;exact(R u o v k(Yn _ _ _ _ _ _ At P)).
Qed.
End QdwX.

Module QdwY.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh QaB.

Import Qaa QdwG.

Import QdwM QdwS QdwU Qdoo Qaf QdwX QdwR Qdoe Qdon.
Definition indexed_fee:=Eval vm_compute in ridge_work 8279 set_price root_price.
Lemma shape q:Yluv q=true ->exists x z,q=YlvC x z.
Proof.
unfold Yluv;intro E.
repeat match type of E with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate E end.
apply andb_true_iff in E as[A B];apply bool_decide_spec in A,B;subst;eexists;eexists;reflexivity.
Qed.
Definition YlvD(p:prog 64):option N:=if Yluv p then Some(YI p+indexed_fee)else if YDv p then Some QdwG.new_bloom_price else if Yluz p then Some Ylv4 else None.
Local Abbreviation root:=YFZ.
Theorem priced_local(base:state 64 HostMemory.HostMemory) (start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Ylux start ->Yb2 root start(Yh guestFn_mpt_set)set_price ->Yb2 root start(Yh guestFn_mpt_root)root_price ->Yb2 root start Y6G Ylv4 ->Yb2 root start YyY new_bloom_price ->
YanT root start cost ->forall p n,
region_quote YlvD silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Count U R0 Hash Bloom Calls p0 n0 Quote.
refine(Y5W YlvD silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YlvD in Q;destruct(Yluv q)eqn:Pick.
{ injection Q as<-;pose proof(counted_path start s q(YP _ _(proj1 M)_ _ Origin)Count At Pick)as Size.
destruct(shape q Pick)as(x&z& ->);exact(counted_call _ _ _ _ _ _ _ _ At Ms Size U R0 r t k E Ok W). }
destruct(YDv q)eqn:Mk.
2:{ destruct(Yluz q)eqn:Hq;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc5 Yluz _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeZ Yluz QG.entry_call))in Is;rewrite Ylv0 in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as<-.
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc5 YDv _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdwY.

Module QdwZ.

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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qdoo Qdu8 Qaa Qfp Qgk Qdoe Qdon QdwF.

Import QdwO.


Section Symbolic.
Variable YlvE:N.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Hypothesis YlvF:forall cost,region_quote QdwY.YlvD silent(QdwM.known_env cost)YFZ=Some(open_value cost(YlvE,final_sites)).
Definition YlvG c:=open_value(Ylup c(YluX 0)QdpB.root_base) (YlvE,final_sites).
Definition allowance c:=YlvG c+(4+YluW).
Lemma YlvH c n m:open_value(Ylup c n m)(YlvE,final_sites)=
YlvE+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+(n+0)))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Hash:Yb2 root start QdwS.Y6G QdwU.Ylv4.
Hypothesis Bloom:Yb2 root start YyY QdwG.new_bloom_price.
Hypothesis Calls:YanT root start c.
Hypothesis U:Yb2 root start(Yh guestFn_mpt_set)set_price.
Hypothesis R:Yb2 root start(Yh guestFn_mpt_root)root_price.
Hypothesis Count:forall s,reached root start YFZ s ->QdwR.Ylux s.
Hypothesis Tails:QdwF.YluY start.
Hypothesis Z:forall s,reached root start YFZ s->mapped s->has_heap s->Yb2 YFZ s(Yh guestFn_compute_state_root)(QdpB.YlkN s).
Lemma YlvI C:12083000000000<=C ->
QdwB.finish_paid C root start YFZ(allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(QdwY.priced_local start s(YaIg c s)At M(Count s At) (Yluq start s At _ _ U) (Yluq start s At _ _ R) (Yluq start s At _ _ Hash) (Yluq start s At _ _ Bloom)
(local_calls start c Calls Tails Z s At Map H)_ _(YlvF(YaIg c s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,YlvG,YaIg;rewrite !YlvH.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6)by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
unfold YluX,QdwE.ridge_work,YluW,QdpB.YlkN,QdpB.YlkM;nia.
Qed.
End EndPrice.
End Symbolic.
End QdwZ.

Module Qdwa.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y.
Strategy opaque[Yrp sys_allowed].
Ltac base_const:=lazymatch type of @YhSy with context[base_addr _=n2w ?c]=>c end.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
 
Definition phase_start(start s0:S)bo arr pl rows n bs cell raw stable rcs:=
w2n bs+80<=w2n(YE bs) /\w2n bs+80<=w2n bo/\
YA8 start bo arr pl rows n bs cell raw stable rcs s0/\Y8V s0 bo arr.
Lemma phase_apart(start s0 s:S)bo arr pl rows n bs cell raw stable rcs:
phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->Y0n start bo arr pl rows n bs cell raw stable rcs s0 s ->Y8V s bo arr.
Proof.
intros(_&_&L&A)St b len J.
exact(A b len(proj2(Yl0H _ _ _ _ _ _ _ _ _ _ _ s0 s L St b len)J)).
Qed.
Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
 
Definition band_state(s:S):=Yov start s bo arr pl rows n bs cell/\Y0n start bo arr pl rows n bs cell raw stable rcs s0 s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yl t=Yl s ->R s ->R t.
Proof.
intros M E(A&St);destruct Geo as(KeyLo&BoLo&L&_).
destruct(Yl0M start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B&St2).
exact(conj B(Yl0I _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)).
Qed.
Local Abbreviation level s:=(forall hp,Yo s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:
mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat&St);destruct Geo as(KeyLo&BoLo&L&_).
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yo in H;rewrite H in Q;injection Q as<-.
destruct(YdT s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(X:Yov start t bo arr pl rows n bs cell/\Y0n start bo arr pl rows n bs cell raw stable rcs s t)
by exact(conj(proj1 X)(Yl0I _ _ _ _ _ _ _ _ _ _ _ s0 s t L St(proj2 X))).
refine(Yl0L start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h(Yab h(n2w 8))M H _ _ _ D B _ _ Cat(proj1 St)).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
Qed.
Lemma checked_ready_forward_band ready wrapper:
mapped ready ->level ready ->follows_route YcwE YRt ready YY5 wrapper ->
R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq YcxC YcxD)ready YcxD mid)in Step;inversion Step;subst.
match goal with H:evaluate(YcxC,_)=(None,_) |- _=>apply YcxE in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YRv)ready YRv wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;
assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));
pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;
eapply(band_state_frame fin _(YQ _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.

Definition ext_keeps_band s lower:=forall e fin rv,YRu s e ->reached checked s ext e ->
evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem checked_prefix_band s sys lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->ext_keeps_band s lower ->
reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhRv s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhS8 wrapper sys(YP _ _(proj1 Ms)_ _(YdO _ _ _ _ _ Way))Last)as Exit.
pose proof(YaE _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::YcwE)
(Seq Qn4.fresh_tx_call YcwD)s YY5 wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YRt)
mid YRt z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdO _ _ _ _ _ Rest)as W.
pose proof(YaE _ _ _ _ W);pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;
assert(Direct:YRu s en)by(unfold YRu;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);
destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);
pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;
lazymatch type of Rest with follows_route _ _ ?ready _ _=>
assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));
assert(Mr:mapped ready)by(exact Mf);
pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;
exact(band_state_frame wrapper sys
(path_mapped _ _ _ _ Mr(YdO _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in
phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower ->
(forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
Yvg en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->
Yvg fin bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->
Yvg entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->
Yvg t bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YR guestAst _ d0 D)]).
destruct(YhS3 entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdO _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhSv w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(Yn _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yae _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhS5 input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhRo input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:Yvg en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye8F w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame)
(f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yl t=Yl fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t
(YQ _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.

Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaZ8.Ycyl=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma append_leaves_aligned(s t:S)ret:
mapped s ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaZ8.Ycyj]QaZ8.Ycyl,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qaw.Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaZ8.Ycyj)as[size|]eqn:Sz;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaZ8.Ycyj;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;
repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;
injection Sz as<-;eexists;reflexivity. }
destruct Word as(w& ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z w val(proj1 M)eq_refl Call)as(p&_&_&_&_&_&Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call M)).
pose proof(Yap(strlit "heap_ptr")only_memcpy memcpy_heap(QaZ8.Ycyl,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yo in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as<-;exact(Qjd.Ylo _ _).
Qed.
 
Lemma guarded_append_aligned(s t:S)bo arr cap g args:
mapped s ->cap<8 ->Yvg s bo arr cap ->(forall hp,Yo s hp ->aligned 3 hp) ->
evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->
forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(Al hp Hp)].
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
exact(append_leaves_aligned(set_locals ls(dec_clock s))z rv Ms Body hp Hp).
Qed.

Section Walk.
Context(start:state 64 HostMemory.HostMemory)(lower:N)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Hypothesis BlockLow:w2n(YE bs)<=w2n bo.
Hypothesis PlBo:w2n pl+64<=w2n bo.
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
Local Abbreviation K s:=(band_state start bo arr pl rows n bs cell raw stable rcs s0 s).
Local Abbreviation counted s cap:=(Yvg s bo arr cap).
Lemma k_frame(s t:state 64 HostMemory.HostMemory):mapped s ->Yl t=Yl s ->K s ->K t.
Proof. exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo s t). Qed.
Lemma count_frame(s t:state 64 HostMemory.HostMemory)cap:Yl t=Yl s ->counted s cap ->counted t cap.
Proof. intros E;exact(counted_same bo arr s t cap(f_equal memory E)(f_equal globals E)(f_equal memaddrs E)(f_equal be E)). Qed.

 
Lemma guarded_append_band(s t:state 64 HostMemory.HostMemory)cap g args:
let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->cap<8 ->counted s cap ->(forall hp,Yo s hp ->aligned 3 hp) ->K s ->evaluate(If g call panLang.Skip,s)=(None,t) ->K t.
Proof.
intros call Ms Cap Count Al(A&St)Run.
pose proof(guarded_append_aligned s t bo arr cap g args Ms Cap Count Al Run)as AlT.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(conj A St)].
unfold call in Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YFj en bo arr idx ->w2n idx<8)
by(intros idx J;pose proof(YhSs en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A St))as(Aen&Sen).
pose proof(Yl0O start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body
(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(Yj47 start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YQ _ _ _ _ Body Ms)eq_refl(conj Az _)).
exact(Yl0I _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.

Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->counted t 8/\ K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaD(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u&First&Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YhS9 s u bo arr cap g args Ms Small C First)
(guarded_append_band s u cap g args Ms Small C _ V First)).
exact(Yj4T start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->
evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap/\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&rv&mid&last&Args&Look&AtC&Body&AtQ&Rest&Fr&Cl).
assert(Fn:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm&Vm).
pose proof(YQ _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(conj(count_frame last t 8 Fr(proj1 Vl)) (k_frame last t(YQ _ _ _ _ Rest Mm)Fr(proj2 Vl))).
Qed.
Lemma tail_return cap e:cap<=8 ->tail_ok cap(panLang.Return e).
Proof.
intros Lim s t v At Run Cut C V;split;[|exact(k_frame s t(path_mapped _ _ _ _ M At)(YjD _ _ _ _ Run)V)].
apply(count_frame s t 8(YjD _ _ _ _ Run));destruct C as(i&Hi&St);exists i;split;[lia|exact St].
Qed.
Lemma tail_requests:tail_ok 0 Yxy.
Proof.
let p:=eval vm_compute in Yxy in change Yxy with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return;lia].
Qed.

Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start Yh1 s ->
evaluate(Yh1,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->counted t 8/\ K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1&z1&_&A1&E1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2&z2&_&A2&E2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3&z3&_&A3&E3& ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in*end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(YeN _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs&pc&ls&rt&value&fin&last&Args&Look&_&Body&AtQ&Rest&Fr&Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _;reflexivity|discriminate Look]. }
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(YdT e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp&H&Grow&Hi& -> &Mem&G)end.
pose proof V1 as((((_& (idx&Journal) &_) &_) &_) &St1).
pose proof Journal as(old&key&lg&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yo s1 hp)in H;unfold Yo in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1&w1& [= <-] &B1&F1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2&w2& [= <-] &B2&F2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3&w3& [= <-] &B3&F3& ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:Yd4S s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yab hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq QaYd.request_loop Yxy,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(QaYd.request_loop,en)=(None,u) /\evaluate(Yxy,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(QaYd.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfQ QaYd.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u&Loop&Tail).
destruct(YhSi HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA&_&ByteA&_).
assert(AtU:reached QG.entry_call start Yxy u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j&Small&State);exists j;split;[exact Small|].
apply(Yd4T s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals&Keep).
assert(Top:Yo u next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(Yj4T start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_&BoLo&L&_).
enough(X:Yov start u bo arr pl rows n bs cell/\Y0n start bo arr pl rows n bs cell raw stable rcs s1 u)
by exact(conj(proj1 X)(Yl0I _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1(proj2 X))).
refine(Yl0L start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top _ _ DomU ByteU _ _(proj1 V1)(proj1 St1)).
- destruct Bounds;lia.
- intros _;exact Alv.
- intros a _ Below _;exact(Keep a Below).
- intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
assert(Cw:lower<=clock w3)by(change(lower<=clock z3)in Cut;rewrite Cl in Cut;exact Cut).
pose proof(tail_requests u w3 v AtU Tail Cw Cu Vu)as Vw.
pose proof(YQ _ _ _ _ Tail(path_mapped _ _ _ _ M AtU))as Mw.
split;[refine(count_frame w3 _ 8 _(proj1 Vw))|refine(k_frame w3 _ Mw _(proj2 Vw))];exact Fr.
Qed.
End Walk.
Theorem request_vectors_kept input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yl09 start bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start YaV b ->reached YaV b Yh1 s ->
evaluate(Yh1,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->
Yj s bo 64=panSem.Word(n2w 0) ->Yov start s bo arr pl rows n bs cell ->
YA8 start bo arr pl rows n bs cell raw stable rcs s ->Y8V s bo arr ->
Yvg t bo arr 8/\ Yov start t bo arr pl rows n bs cell/\Y0n start bo arr pl rows n bs cell raw stable rcs s t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart.
pose proof(YzK input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Yl0S input ctxt s0 k high D U0 P0 Seeds)as Vectors.
destruct VecAt as(Places&first&Rfirst&CatFirst&Praw&Pstable&Prcs).
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YfG start b b1(proj1 M)Rb0 Rb)as<-.
pose proof(YfG start b first(proj1 M)Rb0 Rfirst)as<-.
assert(U:YD QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YC QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(YaE _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yqe input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YE bs)+64<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(Yo0 input ctxt s0 k out Yh1 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
split;[lia|exact PlB]. }
destruct Dim as(G1&G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(Yl08 _ _ _ _ _ _ _ _ _ _ _ _ Loop)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked
s t v At Run Cut(YhT6 s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(Ct&St&Wt);[|exact(conj Ct(conj St Wt))].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx&Lx).
destruct(Y6i start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(YhSw start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(YaE _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)
as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj4L start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
destruct(Yl0Q input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs
D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy&Ly&Vy).
split;[|exact Ly].
exact(conj Sy(Yl0I _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)).
- intros q g w Vq Eq Tq Cq(Sq&Lq).
pose proof(Yn _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj44 input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo
Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
split;[|split;[exact Sg|]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YP6 g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(Yefm q bo arr idx Out))).
+refine(Yl0I _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq _).
refine(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs _ Eq Tq Sq(proj1 Lq)).
destruct(Y52 q g w(YP _ _(proj1 M)_ _ Rq)Eq)as(target&Target).
destruct(Ydb6 input ctxt s0 k q high target D Rq Target
ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2&B2&Path2&_).
pose proof(YfG start b b2(proj1 M)Rb B2)as<-;exact Path2.
Qed.
End Qdwa.

Module Qdwb.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO Qdwa.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Strategy opaque[Yrp sys_allowed].
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
 
Lemma tail_shape:Yfp=Seq YM4(Seq panLang.Skip(Seq YiU(Seq panLang.Skip(Seq YAo YyC)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
 
Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->lreach(Seq a b)s YA0 e ->
exists w,evaluate(a,s)=(None,w) /\lreach b w YA0 e.
Proof.
intros Leaf R;destruct(Qel.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[vm_compute in E;discriminate E| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Import Qc2W Qc2X.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yl0A start(high+1) ->
Yl09 start bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start YaV b ->reached YaV b Yfp last ->
Ya last(strlit "pl")pl ->
FLOOKUP(globals last)YaH=Some(ValWord nib) ->FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->
Yk97 start last bo arr pl rows n bs cell ->
YA8 start bo arr pl rows n bs cell raw stable rcs last ->Y8V last bo arr ->
lreach Yfp last YA0 e ->high+1<=clock e ->
exists z,reached YaV b YyC z/\lreach YyC z YA0 e/\
Yvg z bo arr 8/\Yov start z bo arr pl rows n bs cell/\Y0n start bo arr pl rows n bs cell raw stable rcs last z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(U:YD QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YC QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YM4 _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2&E2&W2).
destruct(past_leaf YiU _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4&E4&W4).
destruct(past_leaf YAo _ _ _ ltac:(vm_compute;reflexivity)W4)as(z&E5&W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaV b(Seq panLang.Skip(Seq YiU(Seq panLang.Skip(Seq YAo YyC))))s1)
by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaV b(Seq YiU(Seq panLang.Skip(Seq YAo YyC)))s1)
by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaV b(Seq panLang.Skip(Seq YAo YyC))s3)
by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaV b(Seq YAo YyC)s3)
by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaV b YyC z)
by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(YaE _ _ _ _(Yac _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YQ _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YQ _ _ _ _ E3 M1).
 
pose proof(Yk9C start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeG(strlit "pl")(YM4,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YM4 with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaH::strlit "heap_ptr"::strlit "ws"::Yag true::Yhv) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaH::strlit "heap_ptr"::strlit "ws"::Yag true::Yhv))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(Yjns _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:Y0n start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk99 start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl0L start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yo in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
 
assert(At3:reached QG.entry_call start YiU s1)
by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj4f start s1 bo arr pl rows n bs cell ArrLo(Yjns _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjp6 input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low
Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Yk97 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(Yl0I _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(Yjns _ _ _ _ _ _ _ _ _ Q3)as State3.
 
assert(Pos:clock s3<>0)by exact(YkC _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbC _ _ _ _ _ Run5 Logic.I)as(vs&pc&ls&rt&v&y&Vals&Look&Body&_&Ez).
assert(Fn:exists ps rt0,FLOOKUP Yi(strlit "process_general_purpose_requests")=Some(ps,(Yh1,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rt0&Fn);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in*.
assert(Path:reached YaV b Yh1 en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(Yl0M start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE&StepE).
pose proof(Yl0I _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Y8V en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(request_vectors_kept input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy
(proj2 Count3)StateE(proj1 StepE)ApartE)as(CountY&StateY&StepY).
pose proof(Yl0I _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YQ _ _ _ _ Body M3).
destruct(Yl0M start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ&StepZ).
exists z;split;[exact T5|split;[exact W5|split;[rewrite Ez;exact(Qc2X.counted_same bo arr y _ 8 eq_refl eq_refl eq_refl eq_refl CountY)|split;[exact StateZ|]]]].
exact(Yl0I _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ).
Qed.
End Qdwb.

Module Qdwc.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP Qdwb.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


 
Definition bloom_binding(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "bloom")|_=>false end.
Example bloom_binding_writers:forallb(YaG bloom_binding QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tail_floor:YCI Yfp=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlvJ input ctxt s0 k high b last e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yl0A start(high+1) ->
YgD start ->
(forall b,reached QG.entry_call start YaV b ->YlC YaV b(YiN start)YduY) ->
(forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdRl start entry) ->
Yl0Y start ->Yl0X start(high+1) ->
reached QG.entry_call start YaV b ->reached YaV b Yfp last ->
lreach Yfp last YA0 e ->high+1<=clock e ->
exists bo idx he,reached QG.entry_call start YA0 e/\Yo e he/\w2n he<=w2n Yz/\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ w2n bo+88<=w2n he/\ w2n idx<=8/\ Yj e bo 64=panSem.Word idx/\
w2n YG<=w2n bo/\ Y1Y start(bo+n2w 64)%w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(YaE _ _ _ _(Yac _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)
as(z&Rz&Wz&Small&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yo z hz).
{ destruct(Yl0G _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Yl0j input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&Hze&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yz).
{ refine(Yo9 bloom_binding Yfp last e YA0(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yac _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yo in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
destruct Small as(idx&Bound&hp&buf&bs1&tab&PhRay&_&_&FitBo& (_&_& (ptr&Hptr&Lptr&_) &Fields) &_).
unfold Yo in Hz;rewrite Hz in Hptr;injection Hptr as<-.
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&_&Cell).
exists bo,idx,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)Yfp last YA0 e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Way)));exact BoL. }
split;[lia|split;[exact Bound|]].
split.
{ unfold Yj in*;rewrite Rec;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(proj1 VecAt)as(b1&_&_&_&_&Sw&Low&_&_&BoLo).
assert(KeyNow:FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs)).
{ destruct Lz as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_&Cat&_) &_) &_);exact(proj1(proj1 Cat)). }
split;[lia|].
refine(Yl0i input ctxt s0 k z bs _ D(Yn _ _ _ _ _ _ Rb Rz)KeyNow _).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qdwc.

Module Qdwd.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import Parameters.
Import QdRT QdwS QagA Qafx QdRS Qfp.
Lemma YlvK key size q(s e:S)hp:w2n(n2w size:word 64)=size ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
lreach(YdTk key size q)s Y6G e ->
exists u,lreach(YdTk key size q)s q u/\lreach q u Y6G e/\mapped u/\Ya u(strlit key)hp/\
memory u=memory s/\Yo u(Yab hp(n2w size)) /\
w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yz.
Proof.
intros Off M Hp Cap Path;pose proof(proj1 M)as C.
destruct(QjV.YgU _ _ _ _ _ _ _ _ Path)as[(Bad&_)|(body&ls&rt&val&z&Entry&Run&Shape&Srt&Rest)];[discriminate Bad|].
assert(A:extra.OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
destruct(YpX s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
pose proof(YQ _ _ _ _ Run M)as Mz.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yo s ptr)in P;unfold Yo in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|exact Shape|exact Srt]]|].
split;[exact Rest|split;[exact Mz|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|split;[specialize(Space Cap);rewrite Off in Space;exact Space|exact Limit]]]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Definition YlvL:=match Qafn.withdrawal_root_allocation with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition wa:exp 64:=Var Global(strlit "wd_rlp_slices").
Definition wb:exp 64:=panLang.Load One(Op asm.Add[loc "pl";Const(n2w 56)]).
Definition trie:=YdTl[wa;wb;loc "wroot"].
Lemma YlvM:Qafn.withdrawal_root_allocation=YdTk "wroot" 32(Seq trie(YdTk "rqh" 32(Seq Y6G YlvL))).
Proof. vm_compute;reflexivity. Qed.
Definition seek:=QjV.hasc(strlit "compute_requests_hash").
Lemma YlvN a b(s e:S):seek a=false ->lreach(Seq a b)s Y6G e ->
exists w,evaluate(a,s)=(None,w) /\ lreach b w Y6G e.
Proof.
intros Off Path;destruct(Qel.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|X]];[discriminate Eq| |exact X].
exfalso;unfold seek in Off;rewrite(QjV.YeQI(strlit "compute_requests_hash")_ _ _ _ L ltac:(vm_compute;reflexivity))in Off;discriminate.
Qed.
Lemma YlvO(s e:S):lreach(Seq Y6G YlvL)s Y6G e ->e=s.
Proof.
intro Path;destruct(Qel.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|(w&_&R)]];[discriminate Eq| |].
- destruct(lreach_first _ _ _ _ L)as[(_&A)|(q&t&Edge&_)];[congruence|inversion Edge].
- pose proof(QjV.YeQI(strlit "compute_requests_hash")_ _ _ _ R ltac:(vm_compute;reflexivity))as Bad;vm_compute in Bad;discriminate.
Qed.
Lemma YlvP:floor_ok YyY=true.
Proof. vm_compute;reflexivity. Qed.
Import QagA Qafx QdRS Qfp QdRT QdwS.
Theorem YlvQ input ctxt s0 k(s e:S)hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->
(forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdRl start entry) ->
reached QG.entry_call start YA0 s ->lreach YA0 s Y6G e ->
Yo s hp ->w2n hp<=w2n Yz ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->
Y1Y start a ->memory e a=memory s a.
Proof.
intros D start Pairs Inputs At Path H Cap Low High Key.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in At,Path.
destruct(YlvK "bloom" 256 _ s e hp eq_refl Ms H Cap Path)as(u&U&Wu&Mu&Out&Mem&Hu&Du&Lu).
destruct(YlvN YyY _ _ _ eq_refl Wu)as(z&Bloom&Wz).
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ U))as Au.
assert(B:reached QG.entry_call start YyY u)by(eapply reached_child;[exact Au|apply seq_left_run]).
set(F:=Yl0h(fun x=>x=a)(memory s)).
assert(Phys:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds F(memory z)).
{ refine(YdUf start u z(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))hp(Yab hp(n2w 256))F M Base B Out Hu Lu ltac:(lia)_ _ Bloom).
- intros x Cx;change(x=a)in Cx;subst x;lia.
- rewrite Mem;intros x _;reflexivity. }
assert(Az:reached QG.entry_call start Qafn.withdrawal_root_allocation z)
by(eapply reached_child;[exact Au|apply seq_right_run;exact Bloom]).
pose proof(YQ _ _ _ _ Bloom Mu)as Mz.
assert(HU:has_heap u)by(exists 0,(Yab hp(n2w 256));split;[exact Hu|lia]).
destruct(YhK YyY u z None YlvP Mu HU Bloom eq_refl)as(R&l&hz&Hz&_&Lz).
rewrite(YDg u _ Hu Lu),(YDg z _ Hz Lz)in R.
rewrite YlvM in Az,Wz.
destruct(YlvK "wroot" 32 _ z e hz eq_refl Mz Hz Lz Wz)as(w&Pw&Ww&Mw&Ow&Memw&Hw&Dw&Lw).
destruct(YlvN trie _ _ _ eq_refl Ww)as(t&Build&Wt).
pose proof(Yn _ _ _ _ _ _ Az(Yac _ _ _ _ Pw))as Aw.
assert(Ac:reached QG.entry_call start trie w)by(eapply reached_child;[exact Aw|apply seq_left_run]).
destruct(YdU6 input ctxt s0 k w t wa wb(strlit "wroot")hz(Yab hz(n2w 32))F D Pairs Ac)as(Ht&Pt).
- intros ls Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ow.
- exact Hw.
- pose proof(w2n_lt(Yab hz(n2w 32)));lia.
- intros x Cx;change(x=a)in Cx;subst x;split;[exact Low|split;[lia|split;[exact Key|left;lia]]].
- rewrite Memw;exact HeldZ.
- exact Build.
- destruct(YlvK "rqh" 32 _ t e(Yab hz(n2w 32))eq_refl(YQ _ _ _ _ Build Mw)Pt Lw Wt)as(y&_&Wy&_&_&Memy&_).
rewrite(YlvO _ _ Wy),Memy;exact(Ht a eq_refl).
Qed.
End Qdwd.

Module Qdwe.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QarF QPW.












Import Qaf Qcm QbH QbC QkB QEX QgC Qw6 Qa4 QaF Qcx Qix Qap QbB Qce QaY Qpj QlB QcIA Qcy.




Import QZL QXw QsB Qaei Qaer Qao QU Qac Qaem Qaeu Qaev QBy Qaex Qaez.


Import Qaeq QafH QafL.


Import QahR Qq3 QGh QiW QnV QBK QaJS.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5.

Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk QafG QmB Qaee Qaef Qaey QwL QeM QeO QJm Qfm QiJ Qlh Qyv QaM QvD Qaa Qa2 QahP Qag9 QagA QdRT Qcq4 Qcpt Qcps Qcb QdMp QdRU QdRb QdRg QdRh QaE Qat.

Local Opaque evaluate Yi guestAst source_work.
Import QdRi QdwS QdwU Qdwc Qdwd QdRk.
Theorem YlvR d:2<=d ->covered_exit_facts_late d ->YjF Y6G Ylv4.
Proof.
intros Two Exits;refine(YkhR d _ _ _).
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ YkOC(YaA _ _ YfK Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZs input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Ylv1 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhS d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(YlvJ input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl15 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl18 start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&idx&he&Ae&He&Le&Bo&Bound&Small&Cell&Low&Key).
assert(Bs:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo)).
{ pose proof(path_mapped _ _ _ _ M Ae)as Me.
rewrite(proj2(Yak _ _(proj1 block_output_name_checked)YA0 e Y6G s(proj1 Me)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Rest)));exact Bo. }
refine(hash_entry s bo idx Ms Bs _ Small r t j E Ok W).
unfold Yj in*;refine(eq_trans(YlvQ input ctxt s0 k e s he(bo+n2w 64)%w D Sites Inputs Ae Rest He Le _ _ Key)Cell);
rewrite Yq by(pose proof(w2n_lt he);lia);lia.
Qed.
End Qdwe.

Module Qdwf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei QxA QsO QK8 QKP QmO QbS Qa1 Qe5.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAP.
Definition sharp_base:N:=YW2+6200.
Definition sharp_rate:N:=YW2+100.
Definition sharp_steps(n:N):N:=sharp_base+sharp_rate*N.min(n/136)YkTm.
Definition sharp_price(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_]=>sharp_steps(w2n n)|_=>sharp_steps 0 end.
Definition sharp_most:N:=sharp_base+sharp_rate*YkTm.
Lemma sharp_below n:sharp_steps n<=sharp_most.
Proof. unfold sharp_steps,sharp_most;pose proof(N.le_min_r(n/136)YkTm);nia. Qed.
Local Opaque YW2.
Definition sharp_env(i:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "i",ValWord i);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Definition tail_env(r c:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "rem",ValWord r);(strlit "i",ValWord c);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Ltac reduce_sharp:=lazy[panSem.ValWord ev evs word_of words_of op_word fresh YgZ str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name sharp_env
List.app rev List.rev YkP2 YdzF sharp_table specs priced returns Ygo].
Lemma sharp_finish d r c st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=a+YW2+800 ->kx k) ->(forall v w' k,k<=a+YW2+800 ->kr v w' k) ->
vc sharp_table(goes sharp_table d)YkPz(tail_env r c st p n o)w a kx kb kn kr.
Proof.
intros Hx Hr;destruct o as[[o]|?|? ?];unfold tail_env,sharp_table,YkPz,YkPy,guestFn_keccak256;reduce.
all:gwalk;try solve[settle];pay Hx Hr.
Qed.
Definition sharp_step:N:=YW2+40.
Definition sharp_state(st:panSem.v 64) (p n:word 64) (o:panSem.v 64)a0(l:env) (_:world) (a:N):Prop:=exists m,m*136<=w2n n/\absorbed p m/\
l=[(strlit "i",ValWord(n2w(m*136)));(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)] /\a<=a0+sharp_step*m.
Lemma sharp_count(n:N)p m:m*136<=n ->absorbed p m ->m<=N.min(n/136)YkTm.
Proof. intros H A;apply N.min_glb;[exact(YkQ4 _ _ H)|exact(YkTn _ _ A)]. Qed.
Lemma sharp_loop d st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn kr:a<=1770 ->
(forall k,k<=sharp_steps(w2n n) ->kx k) ->
(forall m w k,m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->k<=1780+sharp_step*m ->kn(sharp_env(n2w(m*136))st p n o)w k) ->
goes sharp_table(Datatypes.S d) (While absorb_guard YkQ5) (sharp_env(n2w 0)st p n o)w a kx kb kn kr.
Proof.
intros Start Hx Hn.
apply(Yfk(sharp_state st p n o 1770)).
{ exists 0;split;[apply N.le_0_l|split;[left;reflexivity|split;[reflexivity|lia]]]. }
intros l u b(m&Le&Ab& -> &Pay);unfold absorb_guard,YkQ5,YkPx,guestFn_keccak256,sharp_table;reduce.
pose proof(YkTn _ _ Ab)as Few;unfold YkTm in Few.
assert(Room:w2n(n2w(m*136)+n2w 136:word 64)%w=m*136+136)by(rewrite word_add_n2w;apply small_word;unfold wrap;lia).
pose proof(sharp_count _ _ _ Le Ab)as Count.
assert(Paid:b+YW2+4000<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
split;[apply Hx;unfold after;lia|split;intro G].
- apply Yvp in G;cbn[word_cmp]in G;rewrite YqR,Room in G.
assert(More:(m+1)*136<=w2n n)by(destruct(N.ltb_spec(w2n n) (m*136+136));[discriminate G|lia]).
gwalk;try(apply Hx;unfold after in*;lia).
match goal with H:YkTh _ _|- _=>rename H into Rd end;unfold YkTh in Rd;cbn[ValWord]in Rd.
exists(m+1);split;[exact More|split;[exact(YkTo _ _ Ab Rd)|split;[rewrite word_add_n2w;replace(m*136+136)with((m+1)*136)by lia;reflexivity|unfold after,sharp_step in*;lia]]].
- apply YAu in G;cbn[word_cmp]in G;rewrite YqR,Room in G.
assert(Last:w2n n<m*136+136)by(destruct(N.ltb_spec(w2n n) (m*136+136));[assumption|discriminate G]).
refine(Hn m u _ Le Ab Last _);unfold after;lia.
Qed.
Lemma sharp_remainder d m st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->a<=1780+sharp_step*m ->
(forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->
vc sharp_table(goes sharp_table d)YkPy(sharp_env(n2w(m*136))st p n o)w a kx kb kn kr.
Proof.
intros Le Ab Last Pay Hx Hr;pose proof(remaining n m Le Last)as Rem;pose proof(sharp_count _ _ _ Le Ab)as Count.
set(r:=(n-n2w(m*136))%w)in*.
assert(Paid:a+YW2+4400<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
assert(Copy:forall x y,copy_price[x;y;ValWord r]<=2250).
{ intros x y;unfold copy_price,YkPf,scan_steps;cbn[List.rev List.app ValWord];pose proof(N.div_mod(w2n r)8 ltac:(discriminate));pose proof(N.mod_lt(w2n r)8 ltac:(discriminate));lia. }
rewrite(proj2 YkQ0).
cbn[vc]. cbv zeta. costs;split;[apply Hx;unfold after;lia|].
hold sharp_table d YkPz;reduce_sharp.
fold r.
gwalk.
all:try solve[settle].
all:try(apply Hx;YWb;unfold after in*;lia).
all:try match goal with H:_<=copy_price _|- _=>pose proof(N.le_trans _ _ _ H(Copy _ _))as Cp;clear H end.
all:try(apply Hx;YWb;unfold after in*;lia).
- unfold fits,YkPf;cbn[List.rev List.app ValWord];unfold wrap;lia.
- match goal with H:YkPg _ _|- _=>rename H into In end;unfold YkPg in In;cbn[ValWord]in In.
apply YkQ6;refine(sharp_finish d r(n2w(m*136))st p n o _ _ kx kb kn kr _ _);[intros kz Hk;apply Hx|intros vz wz kz Hk;apply Hr;[|intro Short]].
1,2:YWb;unfold after in*;lia.
assert(m=0)as ->by lia;rewrite Rem in In;change(n2w(0*136):word 64)with(n2w 0:word 64)in In;rewrite(proj1 WORD_ADD_0),N.sub_0_r in In;exact In.
Qed.
Lemma keccak_goes(p n:word 64)o w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->
goes sharp_table 30(Yh guestFn_keccak256) [(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;assert(Base:sharp_base<=sharp_steps(w2n n))by(unfold sharp_steps;lia).
rewrite(proj1 YkQ0);apply YkPN;[reflexivity|].
cbn[vc];cbv zeta;costs;split;[apply Hx;unfold after,sharp_base in*;lia|].
hold sharp_table 29%nat YkPy;reduce_sharp;gwalk;try solve[settle];try(apply Hx;YWb;unfold after,sharp_base in*;lia).
refine(sharp_loop 28 _ p n o _ _ kx _ _ kr _ Hx _);[YWb;unfold after in*;lia|].
intros m u kz Le Ab Last Pay;apply YkQ6;exact(sharp_remainder _ m _ p n o u kz kx _ _ kr Le Ab Last Pay Hx(fun v w' k' H In=>Hr v w' k' H In)).
Qed.
Theorem keccak_spec F:@spec_ok F(strlit "keccak256") (priced sharp_price YkPs).
Proof.
apply(body_ok F sharp_table 30 _ _ _ _ _(YkTp F)Ya67 eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(keccak_goes p n(ValWord o)w kx kr Hx Hr).
Qed.
End Qdwf.

Module Qdwg.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QAP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4n.

 
Import Qdwf.
Definition sharp_bloom_table:specs:=[(strlit "heap_mark",Ygo 2);(strlit "heap_release",Ygo 5);(strlit "alloc",Ygo 84);(strlit "keccak256",priced sharp_price YkPs)].
Lemma sharp_bloom_table_ok F:@specs_ok F sharp_bloom_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkPp);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply keccak_spec|apply specs_nil].
Qed.
Definition sharp_entry_price:N:=sharp_base+1000.
Definition bit_state h m b p n a0(l:env) (_:world) (a:N):Prop:=exists j,j<=3/\
l=[(strlit "idx",ValWord(n2w(2*j)));(strlit "h",ValWord h);(strlit "mark",ValWord m);(strlit "bloom",ValWord b);(strlit "entry",ValWord p);(strlit "n",ValWord n)] /\a<=a0+200*j.
Lemma sharp_short n:n<136 ->sharp_steps n=sharp_base.
Proof. intro H;unfold sharp_steps;rewrite(N.div_small n 136 H),N.min_0_l;lia. Qed.
Local Opaque sharp_steps.
Theorem sharp_entry_spec F:@spec_ok F(strlit "add_to_bloom") (guarded YkQo(fun _=>sharp_entry_price)entry_in).
Proof.
apply(body_ok F sharp_bloom_table 30 _ _ _ _ _(sharp_bloom_table_ok F)YkPo eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[b]|?|? ?] [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold YkQo in Few;unfold guestFn_add_to_bloom,sharp_bloom_table;open_step.
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
all:pose proof(sharp_short _ Few)as St.
all:repeat match goal with H:_<=sharp_price _|-_=>cbn[sharp_price]in H;rewrite St in H end.
all:try(apply Hx;unfold after,sharp_entry_price in*;lia).
match goal with H:YkPs _ _|-_=>cbn[YkPs]in H;specialize(H Few);rename H into In end.
match goal with|- goes _ _ _[(_,_);(_,ValWord ?h);(_,ValWord ?m);_;_;_]_ _ _ _ _ _=>apply(Yfk(bit_state h m b p n(sharp_base+250))) | |- goes _ _ _[(_,_);(_,panSem.Val(Word ?h));(_,panSem.Val(Word ?m));_;_;_]_ _ _ _ _ _=>apply(Yfk(bit_state h m b p n(sharp_base+250)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u a(j&Le& -> &Pay);reduce;split;[apply Hx;unfold after,sharp_entry_price in*;lia|split;intro G].
- assert(Lt:j<3).
{ destruct(N.eq_dec j 3)as[->|D];[exfalso;apply Yvp in G;vm_compute in G;discriminate G|lia]. }
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
exists(j+1);split;[lia|split;[rewrite word_add_n2w;replace(2*j+2)with(2*(j+1))by lia;reflexivity|unfold after in*;lia]].
- walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
apply Hr;[unfold after,sharp_entry_price in*;lia|exact In].
Qed.

Definition sharp_log_table:specs:=[(strlit "memzero",guarded fits YkPk(fun _ _=>True));(strlit "add_to_bloom",guarded YkQo(fun _=>sharp_entry_price)entry_in)].
Lemma sharp_log_table_ok F:@specs_ok F sharp_log_table.
Proof. apply specs_cons;[apply YkPl|apply specs_cons;[apply sharp_entry_spec|apply specs_nil]]. Qed.
End Qdwg.

Module Qdwh.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QAP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4n.


Import QdLP QXb Qll Qag8 QdMl Qdwg.
Eval vm_compute in sharp_entry_price.
Lemma topic_round_budget F:@Ycm F YI Y8v 22000.
Proof.
refine(Ytw F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Y8v in change Y8v with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
End Qdwh.

Module Qdwi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QAP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4n.


Import QdLP QXb Qll Qag8 QdMl QdMp QhI QmH QK8 QdRW QdRX Qa0 Qcq4 Qds QaP Qay QdY QaN QGz.

Definition ptr {F}(s:state 64 F)row:=Qbz.Yaa(memory s)row 8.
Lemma topic_read_progress {F}(s t:state 64 F)out row j:
mapped s ->Ya s(strlit "log")row ->Ya s(strlit "out")out ->Ya s(strlit "j")(n2w j) ->
inside(ptr s row)(32*j) ->evaluate(Y8v,s)=(None,t) ->
inside(ptr s row)(32*(j+1)).
Proof.
intros M L O J Bound Run.
destruct(Ya4 _ _ _ _ Run)as(mid&Call&_).
apply Yl0w;[exact Bound|].
apply(Yl0t s mid out Yl0u M Call O).
destruct(eval s Yl0u)as[v|]eqn:E;[rewrite(Yl0v s row j v L J E);reflexivity|].
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&_).
change(OPT_MMAP(eval s)[Var Local(strlit "out");Yl0u;Const(n2w 32)]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "out"))=Some(ValWord out))in O;rewrite O,E in Args;discriminate Args.
Qed.
Import QdRV Qdwh.
Lemma block_topic_walk {F}(s:state 64 F)hp out st pad front row:
YRm s hp out st pad front ->Ya s(strlit "log")row ->Ya s(strlit "j")(n2w 0) ->
Yr6 front out(row+n2w 8)%w ->Qc9.YbL s Ykhv 21400000000000.
Proof.
intros Setup L J Safe r t k Run Good W.
set(I:=fun(x:state 64 F)d=>YRm x hp out st pad front/\Ya x(strlit "log")row/\
exists j,Ya x(strlit "j")(n2w j) /\inside(ptr x row)(32*j) /\j+d=972030000).
assert(Base:I s 972030000)by(exact(conj Setup(conj L(ex_intro _ 0(conj J(conj(or_introl eq_refl)eq_refl)))))).
eapply N.le_trans;[refine(Ynt YI(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y8v I 22000 _ _ _ _ _ Base Run Good k W)|vm_compute;discriminate].
intros x d flag res y(Sx&Lx&j&Jx&Range&Rem)G Nz Tick B Ok.
assert(Max:j<972030000)by(destruct Range as[Zero|(Lo&Z)];[lia|unfold YPc in Lo;unfold YcP in Z;lia]).
split;[intros h;exact(topic_round_budget F(dec_clock x)res y h(proj1 Sx)B Ok)|].
destruct res as[v|];[pose proof(YfQ Y8v eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(Yl0r(dec_clock x)y hp out st pad front Sx B)as(Sy&Keep).
pose proof(topic_read_progress(dec_clock x)y out row j(proj1 Sx)Lx(proj1(proj2 Sx))Jx Range B)as Next.
exists(d-1);split;[lia|split;[exact Sy|split]].
- unfold Ya;rewrite(Ybk(strlit "log")Y8v eq_refl _ _ _ B Logic.I);exact Lx.
- exists(j+1);split.
+pose proof(YhS(strlit "j")Y8v 1 eq_refl(dec_clock x)(n2w j)Jx)as Inc.
rewrite B,word_add_n2w in Inc;exact Inc.
+split;[unfold ptr,Qbz.Yaa;rewrite Keep by exact Safe;exact Next|lia].
Qed.
End Qdwi.

Module Qdwj.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QAP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4n.


Import QdLP QXb Qll Qag8 QdMl QGz QdMm QdMp QdRV Qdwi Qcq4 Qcpt Qay Qcps Qcpx.
Theorem one_block_row {F}(s:state 64 F)hp out st pad front data i:
YRm s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
Yr6 front out(Yvw s data i+n2w 8)%w ->
Qc9.YbL s bloom_log_row 21410000000000.
Proof.
intros Setup P I Safe;pose proof(proj1 Setup)as M;rewrite whole_row.
set(k:=declaration_work Yki0(1+(21400000000000+4))).
assert(B:Qc9.YbL s(Dec(strlit "log")One Ykhx(Seq Ykhy Yki0))
(declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YVP;intros v V.
apply Yzh;[intros r t j;apply(Yki1 F);exact M|].
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
unfold k;apply YVP;intros n N z[= <-].
pose proof(Yj9k s data i v P I V)as ->.
set(row:=Yvw s data i)in*;set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Sb:YRm b hp out st pad front).
{ destruct Setup as(Ms&O&Rest);split;[exact Ms|split;[|exact Rest]].
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O. }
pose proof(proj1(Yl0s b u hp out st pad front Sb Run))as Su.
assert(L:Ya u(strlit "log")row).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply Yzh.
- apply(block_topic_walk _ hp out st pad front row);[| | |exact Safe].
+destruct Su as(M1&O&Rest);split;[exact M1|split;[|exact Rest]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact L.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdwj.

Module Qdwk.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import QdMp Qeg QdMq QbW Qjd QaP QdY Qds Qat QaE.
Local Abbreviation row:=Qag8.bloom_log_row.
Local Abbreviation rows:=Qag8.bloom_rows.
Import QdRU Qdwj.
Definition block_row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
YRm s hp out st pad front/\ Yl0p s logs(Yr6 front out) /\
Ynd s logs=n/\ Ya s(strlit "p")(YoE s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma block_rows_work {F}(s:state 64 F)hp out st pad front logs n:
block_row_inv s hp out st pad front logs n n ->
Qc9.YbL s rows(YI rows+(YI rows+21410000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(Ynt YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row
(fun s fuel=>block_row_inv s hp out st pad front logs n fuel)21410000000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(Yekl x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yekj in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(one_block_row(dec_clock x)hp out st pad front(YoE x logs)i Setup P I(proj2(Cells i L))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YkiC(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
pose proof(Yl0q x u logs _ Layout Keep)as LayoutU.
assert(Cn:Ynd u logs=Ynd x logs)by(unfold Ynd,Qbz.Yaa;rewrite Keep by exact C;reflexivity).
assert(Cp:YoE u logs=YoE x logs)by(unfold YoE,Qbz.Yaa;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold block_row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybk(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybk(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhS(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
End Qdwk.

Module Qdwl.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import QdMp Qeg QdMq QbW Qjd QaP QdY Qds Qat QaE.
Local Abbreviation row:=Qag8.bloom_log_row.
Local Abbreviation rows:=Qag8.bloom_rows.

Import QdMr QGz Qc9 QmH QxA QKP QdLA QdLP QhI QdRU Qdwk QdMs.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
YRm s hp out st pad front ->Ya s(strlit "logs")logs ->Yl0p s logs(Yr6 front out) ->
Ynd s logs<=8388608 ->
Qc9.YbL s(Yh guestFn_logs_bloom)180000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=180000000000000000000-2000000).
assert(Q:Qc9.YbL s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzh;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Yl0p u logs(Yr6 front out)).
{ refine(Yl0q s u _ _ Data _);intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:Ynd u logs<=8388608).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ynd,Qbz.Yaa in Count|-*;rewrite Q;exact Count. }
apply YVP;intros n Nv p Pv i[= <-].
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd u _ _(n2w 8)Lu)(Qbz.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd d _ _(n2w 0)Ld)(Qbz.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoE u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoE u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(Ynd u logs)(Ynd u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb4 u st pad front)by(unfold Yb4;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynd;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzh rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdwl.

Module Qdwm.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QarF QPW.












Import Qaf Qcm QbH QbC QkB QEX QgC Qw6 Qa4 QaF Qcx Qix Qap QbB Qce QaY Qpj QlB QcIA Qcy.




Import QZL QXw QsB Qaei Qaer Qao QU Qac Qaem Qaeu Qaev QBy Qaex Qaez.


Import Qaeq QafH QafL.


Import QahR Qq3 QGh QiW QnV QBK QaJS.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5.

Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk QafG QmB Qaee Qaef Qaey QwL QeM QeO QJm Qfm QiJ Qlh Qyv QaM QvD Qaa Qa2 QahP Qag9 QagA QdRT Qdw6 Qcq4 Qcpt Qcps Qcb QdMp QdRU QdRb QdRg QdRh QaE Qat.

Local Opaque evaluate Yi guestAst source_work.
 
Import Qdwl.
Definition bloom_price:N:=180000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YDv(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YDv p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
 
Definition at_call(s:S)(p:prog 64)(u:S):=(p=YyY/\u=s) \/
exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI YyY+bloom_price.
Lemma call_quote:QbS.normal_quote_using(fun _ _=>None)bloom_only YyY=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qc9.YbL(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qc9.YbL s YyY bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN5(at_call s)YDv _(fun _ _=>None)bloom_only _ YyY bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold YyY,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps YyY sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YDv p))(Qci.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Yl0V t raw safe ->Yl0p t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start YA0 e ->reached QG.entry_call start YyY s ->
Yo e he ->w2n he<=w2n Yz ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->m<=8388608 ->Yl0T e bo raw data m cap ->
lreach YA0 e YyY s ->Qc9.YbL s YyY bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Small Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdUe start s YyY M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qel.YmY _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(Qel.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(Qel.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qci.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yab he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h&_&X&_);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs&Vals&Look&_).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as<-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qc9.YbL ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yab he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yab he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YRm entry(Yab he(n2w 256))he Yc8 Yc7 YG).
{ unfold YRm;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl0W e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yz)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.

Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YjG d s0 k ->YluQ(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->YjF YyY bloom_call_price.
Proof.
intros Two Exits;refine(YkhR d _ _ _).
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ YkOC(YaA _ _ YfK Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZs input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl0o start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhS d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(YluR input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl15 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl18 start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Small Rows Rest r t j E Ok W).
Qed.
End Qdwm.

Module Qdwn.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qdoo Qdu8 QdwM QdwY.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition YlvE:N:=Eval vm_compute in match marked_open YlvD(fun _ _=>None)known_symbol YFZ with Some(n,_)=>n|None=>0 end.
Print YlvE.
Lemma YlvS:marked_open YlvD(fun _ _=>None)known_symbol YFZ=Some(YlvE,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem YlvF cost:region_quote YlvD silent(known_env cost)YFZ=Some(open_value cost(YlvE,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ YlvS).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply YamD].
Qed.
End Qdwn.

Module Qdwo.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdMf Qdvx QF7 Qdvy.
Definition row_bytes:=28368.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Ydv st ->evaluate(Ydv,st)=(None,u) ->
sourceBase<=YQr st/\YQr st+row_bytes<=YQr u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykge start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yo st h)in Ph.
destruct(YaN YI Ydv st)as(k&W).
destruct(Yahe st u k(proj1 Ms)Run W)as
(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycrf decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1& (H1&_) &_&Grow1&_).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkYz start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgh _ _ Ph),(Ykgh _ _ Hu);split;[exact Low|change(w2n h1+27968<=w2n h3<=w2n Yz)in Grow3;unfold row_bytes;lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQr s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQr s ->YQr s+row_bytes<=YQr u<=w2n Yz ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQr u)1 28368)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qdwo.

Module Qdwp.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
 
Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaJ low(globals s).
Definition floor_ok(p:prog 64):bool:=YjS[]p&&YhI p&&excludes_site YlQ Yl2 p.
Import Qfp.
Section VariableRounds.
Context {F:Type}.
Variable C:N.
Theorem YlvT root(start:state 64 F)g body(inv:state 64 F ->N ->Prop):
(forall s n v r u,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
exists price,Yfx C(dec_clock s)body price/\
match r with None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YI(While g body)+price+m<=n|_=>price<=n end) ->
forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->
Yfx C s(While g body) (YI(While g body)+n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(step _ _ _ _ _ Re M H I G Nz ltac:(lia)B nt)as(price&Pay&next).
destruct(YaN YI body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[owed resumes]in X;
try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next&cost);
destruct(YaN YI(While g body)u)as[h Hw];
destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);
rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End VariableRounds.
End Qdwp.

Module Qdwq.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf Qa4 Qc7 QdMf QdMg Qgk Qfp QaS QqD Qav.
Open Scope N_scope.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy Qdwo Qdwp QddA Qdd4.
Definition env:=state 64 HostMemory.HostMemory.
Import QDh Qbi Qa4 Qdl.
Local Opaque evaluate.
Lemma YlvU(start s t:env)ds js:
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
block_transactions s t ds js ->
reached QG.entry_call start Yek s ->
N.of_nat(List.length ds)+heap_rank t<=heap_rank s.
Proof.
intros M B U P Trace;induction Trace;intro At.
- cbn[List.length N.of_nat];lia.
- unfold Yao in H.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:G;try discriminate H.
apply Bool.andb_true_iff in H as[Nz Tick].
apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(Ne:w<>n2w 0)by(intro Eq;subst w;discriminate Nz).
assert(Row:reached QG.entry_call start Ydv(dec_clock s))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
assert(Next:reached QG.entry_call start Yek u).
{ eapply reached_child;[exact At|eapply while_next_run with(w:=w)(r:=None);[exact G|exact Ne|lia|exact H0|left;reflexivity]]. }
destruct(iteration_grows start(dec_clock s)u M B U P Row H0)as(Lo&Up).
pose proof(heap_rank_step s u Lo Up).
specialize(IHTrace Next);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Theorem YlvV input ctxt s0 k s t n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yek s ->evaluate(Yek,s)=(None,t) ->
Ya s(strlit "i") (n2w 0) ->Ya s(strlit "ntx")n ->
Ye5 n - Ye5(n2w 0)<=8279.
Proof.
intros D start M Base U P At Run I Ntx.
destruct(YaN YI Yek s)as[j Work].
destruct(proj2(Yahg s t None j(proj1(path_mapped _ _ _ _ M At))Run Work)eq_refl)as(ds&js&Trace&_).
rewrite<-(Ycqc _ _ _ _ _ _ Trace I Ntx).
pose proof(YlvU _ _ _ _ _ M Base U P Trace At)as Bound.
destruct(YluU input ctxt s0 k s D M U P At)as(hp&Ph&Low&High).
assert(Cap:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(Ykgh s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
lia.
Qed.
End Qdwq.

Module Qdwr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagG QTz QPT QmY Qao QJ Qaf Qa2 QG Qaj QQ Qcn Qde Qai QU Qau Qak Qad QT QN Qay QY Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import Qdwq QaXE Qpp Qb0 Qdl QaP Qaa.
Theorem YlvW input ctxt s0 k init last w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start(Seq Yek Yfp)init ->
evaluate(Yek,init)=(None,last) ->Ya last(strlit "ntx")w ->w2n w<=8279.
Proof.
intros D start Sites At Run End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[Pr Sv].
destruct(Ycqp start init M At)as(u&Pub&_&Eq).
assert(Ntx:Ya init(strlit "ntx")w).
{ unfold Ya in End;rewrite(Ybk(strlit "ntx")Yek eq_refl init last None Run I)in End;exact End. }
assert(N:Ya u(strlit "ntx")w)by(unfold Ya;rewrite<-Eq;exact Ntx).
pose proof(Ycqh start init M At)as First.
assert(Head:reached QG.entry_call start Yek init)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(YlvV input ctxt s0 k init last w D M(Yae _ _ _ D)Pr Sv Head Run First Ntx)as Small.
destruct(YdV6 start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdV8 input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)
as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as<-.
clear -Small Bound. change(Ye5(n2w 0))with 9223372036854775808 in Small. unfold Ye5 in Small.
change(INT_MIN 64)with 9223372036854775808 in Small.
change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*.
change(2^32)with 4294967296 in Bound.
rewrite(N.mod_small n)in Small by lia. rewrite N.mod_small in Small by lia.
rewrite N.mod_small by lia;lia.
Qed.
End Qdwr.

Module Qdws.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagG QTz QPT QmY Qao QJ Qaf Qa2 QG Qaj QQ Qcn Qde Qai QU Qau Qak Qad QT QN Qay QY Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import Qdwq QaXE Qpp Qb0 Qdl QaP Qaa.

Import Qdwr QdwR Qdoo QaY.
Definition YlvX(p:prog 64):=match p with
|Seq panLang.Skip(DecCall _ _ f _ _)=>bool_decide(f=strlit "build_block_access_list_rlp")
|_=>false end.
Definition rights:=List.repeat seq_second 5.
Lemma list_route:unique_route(seq_second::rights)YlvX(Seq Yek Yfp)YFZ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition before(j:nat):=match rest_after j Yfp with Seq a _=>a|_=>panLang.Skip end.
Lemma YlvY {F} p q ds(s u:state 64 F):
framed(strlit "ntx")p=true ->
follows_route(seq_second::ds) (Seq p q)s YFZ u ->Ylux s ->
exists t,follows_route ds q t YFZ u/\Ylux t.
Proof.
intros Frame(body&t&Eq&Step&Rest)Small.
change(Some q=Some body)in Eq;injection Eq as<-.
exists t;split;[exact Rest|].
inversion Step;subst;try assumption.
intros w Ntx;apply Small;unfold Ya in*.
match goal with Run:evaluate(_,_)= (None,_) |- _=>rewrite<-(Ybk _ _ Frame _ _ None Run I);exact Ntx end.
Qed.
Theorem YlvZ input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start YFZ u ->Ylux u.
Proof.
intros D start Sites Site.
destruct(YeF _ _ _ _ start u list_route(evaluate_decls_functions _ guestAst s0 D)Site)
as(init&At&body&last&Eq&Edge&Tail).
change(Some Yfp=Some body)in Eq;injection Eq as<-.
assert(Run:evaluate(Yek,init)=(None,last))by(inversion Edge;subst;assumption).
assert(Small:Ylux last)by(intros w W;exact(YlvW input ctxt s0 k init last w D Sites At Run W)).
destruct(YlvY(before 0%nat) (rest_after 1%nat Yfp) (List.repeat seq_second 4)_ _ eq_refl Tail Small)as(t1&R1&S1).
destruct(YlvY(before 1%nat) (rest_after 2%nat Yfp) (List.repeat seq_second 3)_ _ eq_refl R1 S1)as(t2&R2&S2).
destruct(YlvY(before 2%nat) (rest_after 3%nat Yfp) (List.repeat seq_second 2)_ _ eq_refl R2 S2)as(t3&R3&S3).
destruct(YlvY(before 3%nat) (rest_after 4%nat Yfp) (List.repeat seq_second 1)_ _ eq_refl R3 S3)as(t4&R4&S4).
destruct(YlvY(before 4%nat) (rest_after 5%nat Yfp) (List.repeat seq_second 0)_ _ eq_refl R4 S4)as(t5&R5&S5).
change(YFZ=YFZ/\ t5=u)in R5;destruct R5 as(_& ->);exact S5.
Qed.
End Qdws.

Module Qdwt.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qev Qdq Qac Q2G QkZ QaNj QrW Qca Qaz Qf3 QaZF Qd6 QaYa Qou QaZI QaC.
Definition journal_output_regions key log bo arr b n:=YKd key bo arr b n \/ (b=log/\n=YJ).
Import Qlr Qan.
Definition Ylva {F}(start:state 64 F):=forall b bs,reached QG.entry_call start YaV b ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs<=2732371776.
Theorem journal_floor input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall st,reached QG.entry_call start YaV st ->YaJ 2717909712(globals st) /\ (Ylva start \/YaJ 2749148992(globals st)).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycyz input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvM YkN YoU b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YKr first hdr bo)by(change(YKr(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Yn9 first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Yn9(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ymz input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:Ycz first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycz6 input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaE _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(YfG start st b(proj1 M)Seen Visit)as ->.
assert(Limit:w2n log+16777216<=w2n bo)by exact Past.
assert(HighFloor:YaJ 2717909712(globals b)).
{ change(YaJ 2717909712(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;lia. }
split;[exact HighFloor|]. destruct(N.le_gt_cases(w2n bs)2732371776)as[Small|Large].
- left;intros x r X R. pose proof(YfG start x b(proj1 M)X Visit)as ->.
change(FLOOKUP(globals(Yl b))(strlit "bs")=Some(ValWord r))in R;rewrite<-Frame in R.
change(FLOOKUP(globals first)(strlit "bs")=Some(ValWord r))in R;rewrite B in R;injection R as<-;exact Small.
- right;change(YaJ 2749148992(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[lia|exact High]].
Qed.
End Qdwt.

Module Qdwu.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdPZ QjF QJ QdPa Qa2 Qoo Qel Qbg Qci QdPb Q0C QdNJ Qc9 QbW Qat QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YI loop+(YI loop+price)*710000.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:
mapped start ->Yb2 root start body price ->
reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->
n<=710000 ->YbL s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n/\n-j<=d).
assert(Base:I s 710000)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=710000)in Cap;lia]]]).
intros r t k Run Good W.
refine(Ynt YI withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site&Nw&j&Iw&Bound&Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yc7p x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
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
End Qdwu.

Module Qdwv.
Import Qbf Qaz Qai QZ.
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
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdPI QdPc QdPb Qa2 Qoo Qel Qci Qg6 QbOC QdpJ QdRD QdpF QdpI Qc9 QGz Qat.

Import Qdwu.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start wb s ->
Ya s(strlit "pl")pl ->YbP s bo arr pl rows n bs cell ->
Yb2 wb s(Yh guestFn_create_ether)wd_credit_price ->
Yb2 wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
w2n n<=710000 ->YbL s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc Nlim.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&
hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).

rewrite wb_shape;unfold withdrawal_cost;apply Yzh.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg25 start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtI start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhE _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).

destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yzh _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End Qdwv.

Module Qdww.
Import words.
Import finite_map.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdpD QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdpF QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao Qdwv.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Import QdpQ QdR9 QdpR QdR8 QdpI Qdwv QdIh Qcc QdHB Qa9 Qah Qc8 Qdwt Qdw Qb5 QFJ QdHW QdPI.
Local Example keeps:keeps_key(strlit "bs")Ydj YaV=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_phase:covered_starts(fun _ _ s0 k=>Ylva(set_clock k s0) ->
Yb2 QG.entry_call(set_clock k s0)wb withdrawal_cost).
Proof.
refine(YbZ _ _ _(YaA _ _
(YaA _ _(YaA _ _ Yhr Yc3)(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))
(YaA _ _(YaA _ _(YkzX Yc3 YfK)(YkzY Yc3 YfK))
(YaA _ _(withdrawal_create_price Yc3 YfK)(withdrawal_merge_price Yc3 YfK))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)Small sys r t j Root Ms.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+2)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(Seeds:Yb1(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yos 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.

destruct(YkxU input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yf2 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Yb2 wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkZ5(set_clock k s0)x 0 M0 B U0 P0
(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
assert(Limit:w2n n<=710000).
{ destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkF7 _ _ _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&R0&X&Enter&Eq).
pose proof(Yac _ _ _ _ R0)as Seen.
pose proof(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init)_ _ _ _(YP _ _(proj1 M0)_ _ Rb)keeps Seen))as Same.
destruct(proj1 Prior)as(Bs&_&_&Low&High&_).
assert(BB:FLOOKUP(globals bb)(strlit "bs")=Some(ValWord bs))by(rewrite<-Same;rewrite Eq in Bs;exact Bs).
pose proof(Small bb bs Rb BB);change(2701131776<=w2n rows)in Low;lia. }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl
(YyP(Yhw 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget Limit r t j).
Qed.
End Facts.

Eval vm_compute in Qdwv.withdrawal_cost.
End Qdww.

Module Qdwx.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import QbS QJ.
Local Opaque evaluate Yi source_work.
Lemma Ylvb {F} root(start:state 64 F)f args ps body ret tail:
FLOOKUP Yi f=Some(ps,(body,ret)) ->
~(exists en,reached root start body en) ->
Yb2 root start(Seq(panLang.Call(Some(None,None))f args)tail)
(1+YI(panLang.Call(Some(None,None))f args)).
Proof.
intros Fn Absent s r t k At M E Nt W.
set(c:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root start c s)by(eapply reached_child;[exact At|apply seq_left_run]).
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(c,s))as[[z|]u]eqn:L.
2:{ exfalso;apply Absent;unfold c in L,Site.
rewrite evaluate_eqn in L;cbn[evaluate_body]in L.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(andb _ _)eqn:OK;[|discriminate];destruct(clock s=?0)eqn:Clock;[discriminate|].
eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]]. }
rewrite<-?Ybb in W.
destruct(YaN YI c s)as[j J];rewrite J in W;injection W as<-.
change(1+j<=1+YI c).
unfold c in J,Site;rewrite Ybb in J;cbn[work_layer]in J;unfold Yih in J.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection J as<-;rewrite N.add_0_r;reflexivity].
unfold lookup_code in J;rewrite(proj1 M),Fn in J.
destruct(andb _ _)eqn:OK;[|injection J as<-;rewrite N.add_0_r;reflexivity];destruct(clock s=?0)eqn:Clock;[injection J as<-;rewrite N.add_0_r;reflexivity|].
exfalso;apply Absent;eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]].
Qed.
End Qdwx.

Module Qdwy.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QG Qdw Qb5 Qbk QJU Qa4y.
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Definition Ylvc:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"is_valid_versioned_hashes"]).
Example hashes_unique_check:
forallb(YaG hashes_mark Ylvc)(functions guestAst)=true/\
YeZ(fun p=>negb(separated hashes_mark Ylvc p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ylvd {F}(start s t:state 64 F):code start=Yi ->
reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s ->
reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)t ->s=t.
Proof.
intros C A B;destruct hashes_unique_check as[Closed Static].
exact(Ydb5 _ _ Closed QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s t C Static eq_refl A B).
Qed.
End Qdwy.

Module Qdwz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qge QaB Qir QbNU Qch QcX Qb0 QT Qah Qa3 QU QaV3 QbC Qau Qho QgU Qan Qdo Qbr Qaj QaXV QaXU Qg4 QaM Qb1W Qb1Q Qjp Qa1 Qcb Qea QaY Qbx QQ Qc5 Qab Qai QJ QaZ2 QaXT Qag QaS Qht QcD QN QG Qdb Qfg Qam QgR Qb1S Qd0 QaXw Qay Q7I Qav Qae Qhq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa4y Qdwy.
Lemma Ylve {F} (start s:state 64 F):
mapped start ->reached QG.entry_call start Ym4 s ->
exists entry rv mid,reached QG.entry_call start YJM entry/\
evaluate(YJM,entry)=(Some(panSem.Return rv),mid) /\globals s=globals mid.
Proof.
intros M Root.
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl4[seq_second;seq_second;seq_second] (Ykz "validate_header")_ _ _ _ _ Ym4 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ykz "validate_header")Ycrs Ym4)by(exact(proj2 U)).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf5 no_reads Yg5 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists entry,rv,mid;split;[|exact(conj Run Gl)].
eapply reached_child;[exact V|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]Ycrs)b YJM entry).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
End Qdwz.

Module Qdx0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qge QaB Qir QbNU Qch QcX Qb0 QT Qah Qa3 QU QaV3 QbC Qau Qho QgU Qan Qdo Qbr Qaj QaXV QaXU Qg4 QaM Qb1W Qb1Q Qjp Qa1 Qcb Qea QaY Qbx QQ Qc5 Qab Qai QJ QaZ2 QaXT Qag QaS Qht QcD QN QG Qdb Qfg Qam QgR Qb1S Qd0 QaXw Qay Q7I Qav Qae Qhq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb5 Qgk QOG QaXG Qdi QaN Qfp.
Definition Ylvf:=spine_route(Ykz "execute_block")Ym4.
Definition Ylvg:=spine_route YIh YiK.
Lemma Ylvh:
unique_route Ylvf(Ykz "execute_block")Ym4 Yy6/\
spine_check Ylvf(Ykz "execute_block")(Ykz "execute_block")Ym4=true/\
floor_ok(before_mark(Ykz "execute_block")Ym4)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylvi:
unique_route Ylvg YIh YiK YaV/\
spine_check Ylvg YIh YIh YiK=true/\
floor_ok(before_mark YIh YiK)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma prefix_room {F} mark ds root p(s t:state 64 F):
unique_route ds mark root p ->spine_check ds mark mark root=true ->
floor_ok(before_mark mark root)=true ->mapped s ->has_heap s ->
follows_route ds root s p t ->room t<=room s/\has_heap t.
Proof.
intros U Ch Fl M H Visit.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 M)Visit))as(last&Prefix&Mg).
pose proof(f_equal snd Mg)as Gl;change(globals last=globals t)in Gl.
unfold room,has_heap;rewrite<-Gl.
exact(YhK _ _ _ _ Fl M H Prefix eq_refl).
Qed.
End Qdx0.

Module Qdx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qge QaB Qir QbNU Qch QcX Qb0 QT Qah Qa3 QU QaV3 QbC Qau Qho QgU Qan Qdo Qbr Qaj QaXV QaXU Qg4 QaM Qb1W Qb1Q Qjp Qa1 Qcb Qea QaY Qbx QQ Qc5 Qab Qai QJ QaZ2 QaXT Qag QaS Qht QcD QN QG Qdb Qfg Qam QgR Qb1S Qd0 QaXw Qay Q7I Qav Qae Qhq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb5 Qgk QOG QaXG Qdi QaN Qfp Qdwz Qdx0 Qdwy Qa4y.
Theorem Ylvj {F} (start b:state 64 F):
mapped start ->reached QG.entry_call start YaV b ->
exists entry rv mid,reached QG.entry_call start YJM entry/\
evaluate(YJM,entry)=(Some(panSem.Return rv),mid) /\
(has_heap mid ->room b<=room mid).
Proof.
intros M R;destruct Ylvi as(B&S&T).
destruct(YeF _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0075.Qb1W.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeF _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylvh as(U&Ch&Fl).
destruct(YeF _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct(Ylve start s M Visit)as(i&rv&mid&Reach&Eval&Gl).
exists i,rv,mid;split;[exact Reach|split;[exact Eval|]].
intros Heap.
assert(H:has_heap s)by(unfold has_heap;rewrite Gl;exact Heap).
destruct(prefix_room _ _ _ _ _ _ U Ch Fl(path_mapped _ _ _ _ M Visit)H V)as(L&Hc).
assert(He:has_heap en)by(unfold has_heap;rewrite G;exact Hc).
pose proof(proj1(prefix_room _ _ _ _ _ _ B S T(path_mapped _ _ _ _ M Entry)He Path))as K.
unfold room in*;rewrite G in K;rewrite Gl in L;exact(N.le_trans _ _ _ K L).
Qed.
End Qdx1.

Module Qdx2.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaD Qaw QaP QaO QaG QZ Qad QvH Qaf QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QiY Qcv QfQ QfM Qcq Qn1 Qab QaK QfO QaV Qfl QdLo QaF5 QgT QbW Qac Qhq QbH Qi0 Qag Qaa Qau Qde Qcn Qai QaM Qcf QvD QAk QuO QnM QhV QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qja Qqs Qij QeM QeO Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QyV Qzh QdLU QdLQ QsD QmH QSw Qlh QdMX.

Import QsO QoV QaZ Qae Qcz Qav Qgk Qfp QdMf Qld QdMN QxA QxB QdNa QdNb.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSM QdPE QdLN Qa4y.
 

Import Qdqi Qb5 Qdwy Qdx1.
Definition limited {F}(start:state 64 F)cap:=
forall b,reached QG.entry_call start YaV b ->room b<=cap.
Definition before_price cap:=hashes_flat+hashes_rate*(251658241-cap).
Theorem Ylvk cap:covered_starts(fun _ _ s0 k=>
~limited(set_clock k s0)cap ->Yb2 QG.entry_call(set_clock k s0)YJM(before_price cap)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts)Many.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdqd.hashes_heap _ u M B U P At)as[Heap Cap].
destruct(classic(exists b,reached QG.entry_call(set_clock k s0)YaV b/\cap<room b))as[(b&Visit&Plenty)|No].
2:{ exfalso;apply Many;intros b R;apply N.le_ngt;intro G;apply No;exists b;auto. }
destruct(Ylvj _ _ M Visit)as(i&rv&mid&Reach&Eval&Floor).
pose proof(Ylvd _ _ _(proj1 M)Reach At)as ->.
rewrite E in Eval;injection Eval as -> <-.
destruct(hashes_ok _ _ u At Mu Heap _ _ _ E Nt W)as[X H].
specialize(Floor(H eq_refl)).
change(j+hashes_rate*room z<=hashes_flat+hashes_rate*room u)in X.
unfold before_price;clear -Plenty Cap Floor X;nia.
Qed.
End Qdx2.

Module Qdx3.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt QdLA QdLO QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdMc Qij QeM QeO Qlh Qo8 Qoq QdPD QdPE.


Import Qdu0.

Import Qdu1.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdsV.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaX enc_table f else if bool_decide(f=strlit "nodedb_build")then Some returning_price else YkwL f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))
then Some(0,[f])else option_map Y10(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamS si ph eb f.
 
Definition fast_attempt_rest:N:=Eval vm_compute in match fine_open_quote fast_phase_open(Yh guestFn_run_attempt)with Some(k,_)=>k|None=>0 end.
Print fast_attempt_rest.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YTy(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamD;
intros t[= <-];unfold open_value,fast_pending,YamS;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:YdJ(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YamI _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start:
@Yb2 F root start(Yh guestFn_nodedb_build)returning_price ->
@YiY F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Yfi;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdsV.headers_work F)as H;rewrite QdsV.headers_checked in H;exact H. }

destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Yfi;exact(Ylpq F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply Yfi;exact(YkwS F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:
Yb2 root start(Yh guestFn_nodedb_build)returning_price ->
Yb2 root start YJM vh ->
Yb2 root start(Yh guestFn_state_init)si ->
Yb2 root start(Yh guestFn_payload_header)ph ->
Yb2 root start(Yh guestFn_execute_block)eb ->
Yb2 root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(YNN root start _(fast_phase_prices vh si ph eb)_ _ _(YSR _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End Qdx3.

Module Qdx4.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qbl Qbx Qdqb QaIk QaIn Qaa.
Definition stage(p:prog 64):=match p with Seq a _=>YlmN a|_=>false end.
Lemma Ylvl:
forallb(YaG stage outside_hash)(functions guestAst)=true/\
YeZ(fun p=>negb(separated stage outside_hash p))QG.entry_call=[] /\
forallb(cut_entry stage YlmN(fun _=>true))(functions guestAst)=true/\
Ye7 stage YlmN(fun _=>true)QG.entry_call=true/\
YeZ stage QG.entry_call=[Yc82] /\ no_hash Yc81=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylvm {F}(start head u:state 64 F):
code start=Yi ->reached QG.entry_call start Yc82 head ->
reached QG.entry_call start Y4h u ->reached Y4h head Y4h u.
Proof.
intros C Seed At;destruct Ylvl as(Closed&Static&Check&Init&Sites&Tail).
destruct(Yfm _ _ _ Check _ _ _ _ C Init(eq_refl:Ye7 stage YlmN(fun _=>true)Y4h=false)At)as(q&b&Mark&Seek&Next).
pose proof(Yc5 stage _ _ _ _ C Seek Mark)as Z;rewrite Sites in Z;destruct Z as[<-|[]].
pose proof(Ydb5 _ _ Closed QG.entry_call start Yc82 head b C Static eq_refl Seed Seek)as ->.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(a&x&Child&Visit)];[discriminate Bad|].
change(child_run(Seq Y4h Yc81)b a x)in Child.
pose proof(Yfb _ _ _ _(YP _ _ C _ _ Seek)Child)as Ca.
inversion Child;subst;[exact Visit|].
pose proof(YaT _ _ hash_exclusions _ _ _ _ Ca Tail Visit)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
End Qdx4.

Module Qdx5.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qav QbK Qaf Qbl Qa3K Qa7 QsO.
Import Parameters SourceSemantics.
Import Qau Qa9M Qa9N Qa02 Qp8 Qk2 QjX Qvt QG.
Local Opaque Yi evaluate Yh.
Import QcT Qc9 QaE Qgk Qfp Qae.
Import panProps.
Import Qaa Qab Qeg QdNk QdNl QdNn.
Open Scope N_scope.
Import Qdx4 Qdqb Qdqa QaIk QaIn QU QdY Qdl QbW Qat Qa4.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:
n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->
eval s(Yc7j "ntx")=Some(ValWord w)->w<>n2w 0 ->
evaluate(Yc7n Transactions,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->
j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc7p s _ j n w Le Cap Is Ns G V)|].
pose proof(YhS(strlit "i")(Yc7n Transactions)1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhS(strlit "ntx")(Yc7n Transactions)0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma Ycl8 {F} (head s:state 64 F)n:
mapped head ->n<=2^32 ->count n head ->reached Y4h head Y4h s ->count n s.
Proof.
intros M Cap Seed R.
set(g:=Yc7j "ntx"). set(b:=Yc7n Transactions).
change(reached(While g b)head Y4h s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\count n v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ns&j&Le&Is)|Ex];[|right;exact(YC7 _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>
destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);split;[exact H|exists(j+1);split;[lia|exact J]]end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.

Definition funded {F} (start:state 64 F):=exists head n,
reached QG.entry_call start Yc82 head/\count n head/\ n<=7864320.
Definition fee:=YI Y4h+(YI Y4h+round_fee)*7864320.
Theorem Ylvn {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->funded start ->
Yb2 QG.entry_call start Y4h fee.
Proof.
intros M Base(head&n&Site&Init&Bound)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(Ycl8 head s n(path_mapped _ _ _ _ M Site)Cap Init(Ylvm _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc7j "ntx"). set(b:=Yc7n Transactions).
unfold fee;eapply N.le_trans.
- refine(Ynt YI g b(fun x l=>reached QG.entry_call start Y4h x/\
Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))
round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(YlmL F(dec_clock x) (path_mapped _ _ _ _ M Here) (Ylmi start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start Y4h y/\
Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
exists(n-(i+1));split;[lia|split].
- change Y4h with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc7p x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End Qdx5.

Module Qdx6.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import QdZb QdZh.

Import QdZl QdWX QkL QdMG QdNl.
Definition Ylvo lo k:row:=(strlit "ceil_log2",([(lo,8)],(200,(k,3)))).
Lemma Ylvp F lo d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->row_fine F(Ylvo lo d).
Proof.
intros Low High D.
refine(Ykci F(strlit "ceil_log2") [(lo,8)]200(d,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(lo,8)(w2n n))in B;apply Ykco in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yvp in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- assert(Gd:d<=i).
{ apply YAu in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_ge in G.
assert(C:i=0 \/i=1 \/i=2 \/i=3)by lia.
destruct C as[->|[->|[->| ->]]];vm_compute in Shf;injection Shf as<-;
[change(w2n n<=1)in G|change(w2n n<=2)in G|change(w2n n<=4)in G|change(w2n n<=8)in G];lia. }
lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End Qdx6.

Module Qdx7.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qwf QxA.


Import QdLh QxA QdLB QaP QcV QbS Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition rng:=(N*N)%type.
Definition top:rng:=(0,18446744073709551615).
 
Definition inside(a:rng) (n:N):Prop:=if fst a<=?snd a then fst a<=n/\n<=snd a else fst a<=n \/n<=snd a.
Definition ranged(a:rng) (v:panSem.v 64):Prop:=match v with panSem.Val(Word w)=>inside a(w2n w)|_=>True end.
Definition flat(a:rng):rng:=if fst a<=?snd a then a else top.
Definition renv:=list(mlstring*rng).
Fixpoint rassoc(x:mlstring) (l:renv):option rng:=match l with[]=>None|(y,a)::r=>if YgZ x y then Some a else rassoc x r end.
Fixpoint rdrop(x:mlstring) (l:renv):renv:=match l with[]=>[]|(y,a)::r=>if YgZ x y then rdrop x r else(y,a)::rdrop x r end.
Definition setr x a(l:renv):renv:=(x,a)::rdrop x l.
Definition half:N:=9223372036854775808.
Definition join_rng(a b:rng):rng:=let x:=(N.min(fst a) (fst b),N.max(snd a) (snd b))in
if andb(fst a<=?snd a) (fst b<=?snd b)then if andb(snd a<?half) (half<=?fst b)then(fst b,snd a)else if andb(snd b<?half) (half<=?fst a)then(fst a,snd b)else x
else if fst a<=?snd a then if snd a<?half then if N.max(snd a) (snd b)<?fst b then(fst b,N.max(snd a) (snd b))else top else if half<=?fst a then if snd b<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd b)else top else top
else if fst b<=?snd b then if snd b<?half then if N.max(snd a) (snd b)<?fst a then(fst a,N.max(snd a) (snd b))else top else if half<=?fst b then if snd a<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd a)else top else top
else if N.max(snd a) (snd b)<?N.min(fst a) (fst b)then x else top.
Fixpoint hull(l m:renv):renv:=match l with[]=>[]|(x,a)::r=>match rassoc x m with Some b=>(x,join_rng a b)::hull r m|None=>hull r m end end.
Definition join(o p:option renv):option renv:=match o,p with None,x|x,None=>x|Some l,Some m=>Some(hull l m)end.
Definition join_ret(o p:option rng):option rng:=match o,p with None,x|x,None=>x|Some a,Some b=>Some(join_rng a b)end.

Definition lower_of(a b:rng):option bool:=if snd a<?fst b then Some true else if snd b<=?fst a then Some false else None.
Definition equal_of(a b:rng):option bool:=if andb(fst a=?snd a) (andb(fst b=?snd b) (fst a=?fst b))then Some true else if orb(snd a<?fst b) (snd b<?fst a)then Some false else None.
Definition decide_cmp(c:asm.cmp) (a b:rng):option bool:=match c with
|asm.Equal=>equal_of a b|asm.NotEqual=>option_map negb(equal_of a b)
|asm.Lower=>lower_of a b|asm.NotLower=>option_map negb(lower_of a b)
|asm.Less=>if andb(snd a<?half) (snd b<?half)then lower_of a b else None
|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then option_map negb(lower_of a b)else None
|_=>None end.
Fixpoint range(l:renv) (e:exp 64):rng:=match e with
|panLang.Const c=>(w2n c,w2n c)
|Var Local x=>match rassoc x l with Some a=>a|None=>top end
|LoadByte _=>(0,255)
|Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top
|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top
|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in(0,N.min(snd x) (snd y))
|Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top
|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top
|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end
|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x)
|panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x*2^fst y,snd x*2^snd y)else top
|_=>top end.
 
Definition cut_lower(t:bool) (a b:rng):rng*rng:=if t then((fst a,N.min(snd a) (snd b-1)),(N.max(fst b) (fst a+1),snd b))
else((N.max(fst a) (fst b),snd a),(fst b,N.min(snd b) (snd a))).
Definition cut_equal(t:bool) (a b:rng):rng*rng:=if t then let c:=(N.max(fst a) (fst b),N.min(snd a) (snd b))in(c,c)
else if fst b=?snd b then((if fst a=?fst b then fst a+1 else fst a,if snd a=?fst b then snd a-1 else snd a),b)else(a,b).
Definition cut(c:asm.cmp) (t:bool) (a b:rng):rng*rng:=match c with
|asm.Equal=>cut_equal t a b|asm.NotEqual=>cut_equal(negb t)a b
|asm.Lower=>cut_lower t a b|asm.NotLower=>cut_lower(negb t)a b
|asm.Less=>if andb(snd a<?half) (snd b<?half)then cut_lower t a b else(a,b)
|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then cut_lower(negb t)a b else(a,b)
|_=>(a,b)end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l
|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in
setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l
|_=>l end.
 
Definition below_half(a:rng):rng:=if fst a<=?snd a then(fst a,N.min(snd a) (half-1))else if half<=?fst a then(0,N.min(snd a) (half-1))else(0,half-1).
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with
|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in
if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l
else learn a x(learn b y l) |_=>l end.

 
Lemma inside_of a n:fst a<=n<=snd a ->inside a n.
Proof. intro H;unfold inside;destruct(N.leb_spec(fst a) (snd a));lia. Qed.
Lemma top_all v:ranged top v.
Proof. destruct v as[[w]|?|? ?];cbn;try exact I;pose proof(Ymu w)as B;unfold wrap in B;unfold inside,top;cbn;split;[apply N.le_0_l|lia]. Qed.
Lemma flat_inside a(w:word 64):inside a(w2n w) ->fst(flat a)<=w2n w<=snd(flat a).
Proof.
pose proof(Ymu w)as B;unfold wrap in B;unfold inside,flat;destruct(N.leb_spec(fst a) (snd a));[exact(fun H=>H)|intros _;unfold top;cbn[fst snd];lia].
Qed.
Ltac cases_of:=repeat match goal with|- context[N.leb ?a ?b]=>destruct(N.leb_spec a b)|H:context[N.leb ?a ?b] |- _=>destruct(N.leb_spec a b)
| |- context[N.ltb ?a ?b]=>destruct(N.ltb_spec a b);cbn[andb fst snd]end.
Lemma join_left a b v:ranged a v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ymu w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma join_right a b v:ranged b v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ymu w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma rassoc_drop x l y:rassoc y(rdrop x l)=if YgZ x y then None else rassoc y l.
Proof.
induction l as[|[z a]r IH];cbn[rassoc rdrop];[destruct(YgZ x y);reflexivity|].
destruct(YeO x z)as[->|D];cbn[rassoc].
- rewrite IH;destruct(YeO z y)as[->|E];[reflexivity|destruct(YeO y z);congruence].
- rewrite IH;destruct(YeO y z)as[->|E];[destruct(YeO x z);congruence|reflexivity].
Qed.
Lemma lower_of_sound a b x y t:lower_of a b=Some t ->fst a<=x<=snd a ->fst b<=y<=snd b ->(x<?y)=t.
Proof.
unfold lower_of;intros H A B;destruct(N.ltb_spec(snd a) (fst b));[injection H as<-;apply N.ltb_lt;lia|].
destruct(N.leb_spec(snd b) (fst a));[injection H as<-;apply N.ltb_ge;lia|discriminate H].
Qed.
Lemma equal_of_sound a b(x y:word 64)t:equal_of a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->bool_decide(x=y)=t.
Proof.
unfold equal_of;intros H A B;destruct(andb _ _)eqn:E.
- injection H as<-;apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3];apply N.eqb_eq in E1,E2,E3.
apply bool_decide_spec;rewrite<-(n2w_w2n x),<-(n2w_w2n y);f_equal;lia.
- destruct(orb _ _)eqn:O;[injection H as<-|discriminate H];destruct(bool_decide(x=y))eqn:Q;[|reflexivity].
apply bool_decide_spec in Q;subst y;apply orb_true_iff in O as[O|O];apply N.ltb_lt in O;lia.
Qed.
Lemma less_small(x y:word 64):w2n x<half ->w2n y<half ->word_lt x y=(w2n x<?w2n y).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n x));[lia|];destruct(N.leb_spec half(w2n y));[lia|].
destruct(N.ltb_spec(w2n x) (w2n y));[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Lemma decide_sound c a b(x y:word 64)t:decide_cmp c a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->word_cmp c x y=t.
Proof.
intros H A B;destruct c;cbn[decide_cmp]in H;cbn[word_cmp];try discriminate H.
- exact(equal_of_sound a b x y t H A B).
- rewrite YqR;exact(lower_of_sound a b _ _ t H A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(lower_of_sound a b _ _ t H A B).
- destruct(equal_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;exact(equal_of_sound a b x y u Q A B).
- destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite YqR;exact(lower_of_sound a b _ _ u Q A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite less_small by lia;exact(lower_of_sound a b _ _ u Q A B).
Qed.
Lemma cut_lower_sound t a b x y:(x<?y)=t ->fst a<=x<=snd a ->fst b<=y<=snd b ->
let '(p,q):=cut_lower t a b in(fst p<=x<=snd p) /\(fst q<=y<=snd q).
Proof. intros H A B;destruct t;cbn;[apply N.ltb_lt in H|apply N.ltb_ge in H];split;split;lia. Qed.
Lemma cut_equal_sound t a b(x y:word 64):bool_decide(x=y)=t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->
let '(p,q):=cut_equal t a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros H A B;destruct t;cbn.
- apply bool_decide_spec in H;subst y;split;split;lia.
- assert(D:w2n x<>w2n y).
{ intro E;assert(x=y)as ->by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),E;reflexivity).
rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. }
destruct(N.eqb_spec(fst b) (snd b))as[E|E];cbn;[|split;assumption].
destruct(N.eqb_spec(fst a) (fst b)),(N.eqb_spec(snd a) (fst b));split;split;lia.
Qed.
Lemma cut_sound c a b(x y:word 64):fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->
let '(p,q):=cut c(word_cmp c x y)a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros A B;destruct c;cbn[cut word_cmp];rewrite ?Bool.negb_involutive;try(split;assumption).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YqR;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YqR;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
Qed.
Lemma and_below(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))<=N.min(w2n x) (w2n y).
Proof.
assert(L:forall a b:word 64,w2n(word_and a b)<=w2n a).
{ intros a b;rewrite YkX7;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
assert(R:forall a b:word 64,w2n(word_and a b)<=w2n b).
{ intros a b;rewrite YkX7;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
apply N.min_glb;[apply L|];eapply N.le_trans;[apply R|apply L].
Qed.
Section States.
Context {F:Type}.
Definition knows(s:state 64 F) (l:renv):=forall x a u,rassoc x l=Some a ->FLOOKUP(locals s)x=Some u ->ranged a u.
Lemma lor_below x y k:x<2^k ->y<2^k ->N.lor x y<2^k.
Proof.
intros X Y;assert(H:N.lor x y=N.lor x y mod 2^k).
{ apply N.bits_inj;intro n;destruct(N.ltb_spec n k)as[L|L];[rewrite N.mod_pow2_bits_low by exact L;reflexivity|rewrite N.mod_pow2_bits_high by exact L].
rewrite N.lor_spec,<-(N.mod_small x(2^k)X),<-(N.mod_small y(2^k)Y),!N.mod_pow2_bits_high by exact L;reflexivity. }
rewrite H;apply N.mod_lt,N.pow_nonzero;lia.
Qed.
Lemma lsl_value(x:word 64)k:k<64 ->w2n(word_lsl x k)=(w2n x*2^k)mod wrap.
Proof.
intros L;unfold word_lsl;destruct(N.ltb_spec(dimindex 64-1)k)as[G|_];[change(63<k)in G;lia|].
rewrite w2n_n2w;reflexivity.
Qed.
Lemma or_below(x y:word 64)a b:w2n x<=a ->w2n y<=b ->w2n(word_or x(word_or y(n2w 0)))<=2^N.max(N.size a) (N.size b)-1.
Proof.
intros A B;assert(Z:w2n(word_or y(n2w 0:word 64))=w2n y).
{ unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity. }
unfold word_or at 1;rewrite Z,w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
assert(H:N.lor(w2n x) (w2n y)<2^N.max(N.size a) (N.size b)).
{ apply lor_below;eapply N.le_lt_trans.
1:exact A. 2:exact B. all:eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]. }
lia.
Qed.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as<-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as<-.
pose proof(YkRQ b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E;
(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;
cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply or_below;lia.
- destruct op;destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
destruct(N.ltb_spec(snd p*snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];unfold word_mul;rewrite w2n_n2w.
assert(w2n x*w2n y<=snd p*snd q)by(apply N.mul_le_mono;lia);assert(fst p*fst q<=w2n x*w2n y)by(apply N.mul_le_mono;lia).
change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
- cbn[eval]in E;destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB.
destruct(decide_cmp c _ _)as[t|]eqn:D;[rewrite(decide_sound c _ _ x y t D IA IB);destruct t|destruct(word_cmp c x y)];vm_compute;(split||left);intro;discriminate.
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;
unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
+destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^fst q<=2^w2n y)by(apply N.pow_le_mono_r;lia).
assert(fst p*2^fst q<=w2n x*2^w2n y)by(apply N.mul_le_mono;lia).
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
*replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
*split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
Qed.
Lemma knows_set(s:state 64 F)l x a v:knows s l ->ranged a v ->knows(set_var x v s) (setr x a l).
Proof.
intros K A y b u;unfold setr;cbn[rassoc set_var set_locals locals];rewrite FLOOKUP_UPDATE,rassoc_drop.
destruct(YeO y x)as[->|D].
- intros[= <-]E;destruct(decide(x=x));congruence.
- destruct(YeO x y)as[Q|_];[congruence|];intros B E;destruct(decide(x=y));[congruence|exact(K y b u B E)].
Qed.
Lemma knows_put(s:state 64 F)l x a w:knows s l ->FLOOKUP(locals s)x=Some(ValWord w) ->inside a(w2n w) ->knows s(setr x a l).
Proof.
intros K E A y b u;unfold setr;cbn[rassoc];rewrite rassoc_drop.
destruct(YeO y x)as[->|D];[intros[= <-]Q;rewrite E in Q;injection Q as<-;exact A|].
destruct(YeO x y);[congruence|exact(K y b u)].
Qed.
Lemma knows_learn(s:state 64 F)l e a w:knows s l ->eval s e=Some(ValWord w) ->inside a(w2n w) ->knows s(learn e a l).
Proof.
intros K E A;destruct e as[|[]x| | | | | | | | | | |c e k| | |];try exact K.
- exact(knows_put s l x a w K E A).
- destruct c;try exact K;destruct e as[|[]x| | | | | | | | | | | | | |];try exact K;destruct k as[k| | | | | | | | | | | | | | |];try exact K.
cbn[learn];cbv zeta;pose proof(range_sound s l K(Var Local x))as R;cbn[eval]in E,R.
destruct(FLOOKUP(locals s)x)as[v|]eqn:X;[|discriminate E];specialize(R v eq_refl);destruct v as[[y]|?|? ?];try discriminate E.
unfold ranged in R;apply flat_inside in R,A;unfold wordLang.word_sh in E;cbv beta iota delta[ValWord]in E;destruct(andb(negb _)_);[discriminate E|];injection E as<-.
refine(knows_put s l x _ y K X(inside_of _ _ _));cbn[fst snd];rewrite w2n_lsr in A;set(o:=flat(range l(Var Local x)))in*.
pose proof(N.pow_nonzero 2(w2n k)ltac:(lia))as P;pose proof(N.div_mod(w2n y) (2^w2n k)P)as D;pose proof(N.mod_lt(w2n y) (2^w2n k)P).
set(z:=2^w2n k)in*;set(d:=w2n y/z)in*.
assert(fst(flat a)*z<=d*z)by(apply N.mul_le_mono_r;lia);assert(d*z<=snd(flat a)*z)by(apply N.mul_le_mono_r;lia);rewrite(N.mul_comm z d)in D;lia.
Qed.
Lemma below_half_sound a(x:word 64):inside a(w2n x) ->w2n x<half ->inside(below_half a) (w2n x).
Proof.
unfold below_half;intros A B;unfold inside in A;destruct a as[a0 a1];cbn[fst snd]in*;cases_of;cbn[fst snd];apply inside_of;cbn[fst snd];lia.
Qed.
Lemma refine_sound(s:state 64 F)l e w:knows s l ->eval s e=Some(ValWord w) ->knows s(refine e(negb(bool_decide(w=n2w 0)))l).
Proof.
intros K E;destruct e as[| | | | | | | | | | |c a b| | | |];try exact K;cbn[refine];cbn[eval]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(range_sound s l K a _ A)as IA;pose proof(range_sound s l K b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB.
pose proof IA as IA0;apply flat_inside in IA,IB.
replace(negb(bool_decide _))with(word_cmp c x y).
- pose proof(cut_sound c _ _ x y IA IB)as C;destruct(cut c _ _ _)as[p q];destruct C as[C1 C2].
destruct(andb _(andb _ _))eqn:Neg;[|exact(knows_learn s _ a p x(knows_learn s l b q y K B(inside_of q _ C2))A(inside_of p _ C1))].
apply andb_true_iff in Neg as[N1 Neg];apply andb_true_iff in Neg as[N2 N3];destruct c;try discriminate N1;destruct b as[z| | | | | | | | | | | | | | |];try discriminate N3.
cbn[eval]in B;injection B as<-;apply N.eqb_eq in N3;apply negb_true_iff in N2;cbn[word_cmp]in N2.
refine(knows_learn s l a _ x K A(below_half_sound _ x IA0 _)).
rewrite word_lt_Zs in N2;unfold Zs in N2;rewrite N3 in N2;change(INT_MIN 64)with half in N2;destruct(N.leb_spec half(w2n x))as[G|G];[|exact G].
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ymu x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
Lemma hull_get l m x c:rassoc x(hull l m)=Some c ->exists a b,rassoc x l=Some a/\rassoc x m=Some b/\c=join_rng a b.
Proof.
induction l as[|[y a]r IH];cbn[hull rassoc];[discriminate|];destruct(rassoc y m)as[b|]eqn:M;cbn[rassoc];destruct(YeO x y)as[->|D].
- intros[= <-];exists a,b;auto.
- exact IH.
- intro H;destruct(IH H)as(? & ? &_&Q&_);congruence.
- exact IH.
Qed.
Lemma knows_left s l m:knows s l ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&A&_& ->);apply join_left;exact(K x a u A E). Qed.
Lemma knows_right s l m:knows s m ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&_&B& ->);apply join_right;exact(K x b u B E). Qed.
Lemma knows_leave(t:state 64 F)l x old:knows t l ->knows(set_locals(res_var(locals t) (x,old))t) (rdrop x l).
Proof.
intros K y a u;rewrite rassoc_drop;cbn[set_locals locals];destruct(YeO x y)as[->|D];[discriminate|intros A E].
refine(K y a u A _);revert E;unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence.
Qed.
End States.

 
Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Record result2:={rc:N;rn:option renv;rb:option renv;rr:option rng}.
Ltac open_rc:=try match goal with|- ?a<=rc {|rc:=?x;rn:=_;rb:=_;rr:=_|}=>change(a<=x)end.
Definition row:=(mlstring*(list rng*(N*rng)))%type.
Definition fit(a p:rng):bool:=orb(andb(fst p<=?fst(flat a)) (snd(flat a)<=?snd p)) (andb(snd p<?fst p) (andb(snd a<?fst a) (andb(fst p<=?fst a) (snd a<=?snd p)))).
Fixpoint fits(args pats:list rng):bool:=match args,pats with[] ,[]=>true
|a::r,p::q=>andb(fit a p) (fits r q) |_,_=>false end.
Fixpoint row_of(T:list row)f args:option(N*rng):=match T with[]=>None
| (g,(pats,out))::r=>if andb(YgZ f g) (fits args pats)then Some out else row_of r f args end.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=
let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>
let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with
|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None
|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Definition scoped x(c:N) (o:option result2):option result2:=match o with None=>None
|Some r=>Some {|rc:=c+rc r;rn:=option_map(rdrop x) (rn r);rb:=option_map(rdrop x) (rb r);rr:=rr r|} end.
Definition charged(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=rn r;rb:=rb r;rr:=rr r|} end.
Definition kept e q(l:renv):renv:=List.filter(fun a=>framed(fst a) (While e q))l.
 
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YI p in match p with
|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(price q(setr x(range l e)l))
|Seq a b=>match price a l with None=>None|Some r=>match rn r with
|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end
|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else
match price a(refine e true l),price b(refine e false l)with
|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end
|While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>
match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end
|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with
|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|_=>None end end
|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end
|_=>None end.

 
Section Sound.
Variable F:Type.
Definition row_ok f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->
forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->
forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->
k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Definition rows_ok:=forall f args out,T f args=Some out ->row_ok f args out.
Definition loops_ok:=forall e q n,X e q=Some n ->@Ycm F YI(While e q)n.
Definition meets(o:result2) (r:option(panSem.result 64)) (t:state 64 F) (k:N):Prop:=k<=rc o/\match r with
|None=>exists l,rn o=Some l/\knows t l
|Some panSem.Break=>exists l,rb o=Some l/\knows t l
|Some(panSem.Return v)=>exists a,rr o=Some a/\ranged a v
|Some panSem.Continue=>False|_=>True end.
Hypothesis Ts:rows_ok.
Hypothesis Xs:loops_ok.
Lemma join_l(s:state 64 F)o p l:o=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply knows_left;exact K|reflexivity|exact K]. Qed.
Lemma join_r(s:state 64 F)o p l:p=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply knows_right;exact K|reflexivity|exact K]. Qed.
Lemma ret_l o p a v:o=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply join_left;exact K|reflexivity|exact K]. Qed.
Lemma ret_r o p a v:p=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply join_right;exact K|reflexivity|exact K]. Qed.
Lemma filter_get(P:mlstring ->bool)l x:rassoc x(List.filter(fun a=>P(fst a))l)=if P x then rassoc x l else None.
Proof.
induction l as[|[y b]r IH];cbn[List.filter rassoc fst];[destruct(P x);reflexivity|].
destruct(P y)eqn:Q;cbn[rassoc];destruct(YeO x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:YjB n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->
scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
Proof.
intros[Le Out]Lk Sc;cbn[scoped]in Sc;injection Sc as<-;split;cbn[rc rn rb rr];[lia|].
destruct r as[[]|];try exact Out;destruct Out as(l&E&K);rewrite E;eexists;split;[reflexivity|apply knows_leave;exact K|reflexivity|apply knows_leave;exact K].
Qed.
Lemma ranges_args(s:state 64 F)l es:knows s l ->forall vs,extra.OPT_MMAP(eval s)es=Some vs ->List.Forall2 ranged(List.map(range l)es)vs.
Proof.
intro K;induction es as[|e r IH];intros vs E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;constructor.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[w|];[|discriminate E];injection E as<-.
constructor;[exact(range_sound s l K e v V)|exact(IH w eq_refl)].
Qed.
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=
let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>
let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with
|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match next l' with None=>None
|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YI(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YI(While e q))in*.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as<-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as<-;cbn;lia].
destruct(next _);[injection Q as<-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as<-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-Ybb in W;destruct(YaN YI q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YQ _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaN YI(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Yli]in W;cbn beta iota in Out;try contradiction;
try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YI(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];
cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QO8.YaIS _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybk x(While e p)Fr s t None E Logic.I). }
all:rewrite Ybb in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
rewrite<-Ybb in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaN YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]);
(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YI(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YI(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaN YI p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YI(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as<-;open_rc;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?Ybb,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km);
(destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr];
[first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?Ybb,J in W;destruct(YaN YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YQ _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YI(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite<-Ybb in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaN YI q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaN YI p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- unfold Yih in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YI(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;
try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);
(eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold Yih in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaN YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.

 
Definition known(m:Yox) (T:list row)f args:option(N*rng):=match row_of T f args with Some r=>Some r
|None=>match YaX m f with Some n=>Some(n,top)|None=>None end end.
Definition loop_price(m:Yox)e q:=YdJ(YaX m) (While e q).
Definition body_price m T n p l:=price(known m T) (loop_price m)n p l.
 
Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(negb(List.existsb(YgZ x)r)) (distinct r)end.


 
Definition sink T n(m:Yox)f:Yox:=match FLOOKUP Yi f with None=>m
|Some(ps,(p,_))=>match body_price m T n p[]with None=>m
|Some o=>match YaX m f with Some old=>if rc o<?old then m|+ (f,rc o)else m|None=>m|+ (f,rc o)end end end.
Section Tables.
Variable F:Type.
Definition row_fine(a:row):=row_ok F(fst a) (fst(snd a)) (snd(snd a)).
Lemma fit_sound a p(c:word 64):fit a p=true ->inside a(w2n c) ->inside p(w2n c).
Proof.
unfold fit;intros H A;apply orb_true_iff in H as[H|H].
- apply andb_true_iff in H as[H0 H1];apply N.leb_le in H0,H1;pose proof(flat_inside a c A);apply inside_of;lia.
- apply andb_true_iff in H as[H0 H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3];apply N.ltb_lt in H0,H1;apply N.leb_le in H2,H3.
unfold inside in*;destruct(N.leb_spec(fst a) (snd a)),(N.leb_spec(fst p) (snd p));lia.
Qed.
Lemma fits_sound args pats vs:fits args pats=true ->List.Forall2 ranged args vs ->List.Forall2 ranged pats vs.
Proof.
revert args vs;induction pats as[|p q IH];intros[|a r]vs H V;cbn[fits]in H;try discriminate H;[exact V|].
apply andb_true_iff in H as[H H2];inversion V as[|? v ? w V0 Vr];subst.
constructor;[|exact(IH r w H2 Vr)];unfold ranged in*;destruct v as[[c]|?|? ?];try exact I;exact(fit_sound a p c H V0).
Qed.
Lemma known_ok m T:@Yds F(YaX m) ->List.Forall row_fine T ->rows_ok(known m T)F.
Proof.
intros Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;induction All as[|[g[pats o]]T' Hd _ IH];cbn[row_of]in Q;[discriminate Q|].
destruct(YeO f g)as[->|D];cbn[andb]in Q;[|exact(IH Q)].
destruct(fits args pats)eqn:Ft;[|exact(IH Q)];injection Q as ->.
intros ps body sh L s vs M Loc Sh V;exact(Hd ps body sh L s vs M Loc Sh(fits_sound _ _ _ Ft V)).
- destruct(YaX m f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh L s vs M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n L P s r t k M E Nt W)|intros v _;apply top_all].
Qed.
Lemma loop_ok m:@Yds F(YaX m) ->loops_ok(loop_price m)F.
Proof. intros Env e q n Q;exact(Ye6 _ Env _ _ Q). Qed.
Lemma knows_none(s:state 64 F):knows s[].
Proof. intros x a u H;discriminate H. Qed.
Lemma updates_other(ps:list mlstring) (vs:list(panSem.v 64))x:List.existsb(YgZ x)ps=false ->
forall m:fmap mlstring(panSem.v 64),FLOOKUP(m|++ZIP(ps,vs))x=FLOOKUP m x.
Proof.
revert vs;induction ps as[|p ps IH];intros vs D m;[destruct vs;reflexivity|];destruct vs as[|v vs];[reflexivity|].
cbn[List.existsb]in D;apply orb_false_iff in D as[D0 D];cbn[ZIP];rewrite(proj2(FUPDATE_LIST_THM _)),(IH vs D),FLOOKUP_UPDATE.
destruct(YeO x p);[discriminate D0|destruct(decide _);congruence].
Qed.
Lemma knows_args ps args vs(s:state 64 F):distinct ps=true ->List.Forall2 ranged args vs ->List.length ps=List.length args ->locals s=FEMPTY|++ZIP(ps,vs) ->knows s(List.combine ps args).
Proof.
intros Di V Le Loc x a u A E;rewrite Loc in E;revert E;generalize(FEMPTY:fmap mlstring(panSem.v 64)).
clear Loc;revert args vs Di V Le A;induction ps as[|p ps IH];intros args vs Di V Le A m E;[discriminate A|].
destruct args as[|b args];[discriminate Le|];inversion V as[|? v ? w V0 Vr];subst;cbn[List.combine rassoc distinct]in A,Di;apply andb_true_iff in Di as[Dp Di].
cbn[ZIP]in E;rewrite(proj2(FUPDATE_LIST_THM _))in E;destruct(YeO x p)as[->|D].
- injection A as<-;apply negb_true_iff in Dp;rewrite(updates_other ps w p Dp),FLOOKUP_UPDATE in E;destruct(decide(p=p));[injection E as<-;exact V0|congruence].
- injection Le as Le;exact(IH args w Di Vr Le A _ E).
Qed.


Lemma sink_sound T n m f:@Yds F(YaX m) ->List.Forall row_fine T ->@Yds F(YaX(sink T n m f)).
Proof.
intros Env All;unfold sink;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(body_price _ _ _ _ _)as[o|]eqn:B;[|exact Env].
assert(P:@Yds F(YaX(m|+ (f,rc o)))).
{ refine(YmM m f ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok m T Env All) (loop_ok m Env)p s[]o M(knows_none s)B r t k E Nt W)). }
destruct(YaX m f)as[old|];[destruct(_<?_);[exact P|exact Env]|exact P].
Qed.
End Tables.
End Qdx7.

Module Qdx8.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qwf QxA.


Import QdLh QxA QdLB QaP QcV QbS Qqt Qdx7 QdM5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
 
Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with
|panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end
|Var Local x=>match b with Var Local y=>YgZ x y|_=>false end
|Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end
|Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end
|Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end
|panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end
|_=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with
|panLang.Skip=>match b with panLang.Skip=>true|_=>false end
|Assign Local x e=>match b with Assign Local y f=>andb(YgZ x y) (exp_same e f)|_=>false end
|Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end
|If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end
|_=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b/\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as<- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(YeO x y);[congruence|discriminate H].
- destruct b as[| | | | | | | | |g m| | | | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z].
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | |g m| | | | |];try discriminate H.
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);destruct f,g;reflexivity.
- destruct b as[| | | | | | | | | | |g r s| | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | | | |g r s| | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
Qed.
Lemma prog_same_eq:forall a b,prog_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;cbn[prog_same]in H;try discriminate H;try(match goal with k:varkind|- _=>destruct k end;try discriminate H);
destruct b;try discriminate H;try reflexivity;try(match goal with k:varkind|- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true|- _=>apply andb_true_iff in H as[? ?]end;
repeat match goal with H:exp_same _ _=true|- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true|- _=>apply IH in H;subst|H:YgZ ?x ?y=true|- _=>destruct(YeO x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
 
Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(Yox*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with
|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a
|Some o=>match YaX(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end
|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a
|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Ycm F YI(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Yds F(YaX(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Yds F(YaX m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as<-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as<-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);
destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Yds F(YaX(fst a|+ (strlit f,rc o)))).
{ refine(YmM(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaX(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((YkaP,YkaS),YkaZ)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(Ykaa F)|constructor]. Qed.
End Qdx8.

Module Qdx9.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF QdMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKN length_state.

Import QdqF QdqN.

Definition economical:=leaves|+ (strlit "memzero",QdYD.zero) |+ (strlit "memcpy",QdYD.copy).
Lemma economical_ok {F}:@Yds F(YaX economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaX in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdYD.YkRu F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdYD.zero_bound F ps p sh Decl).
+exact(Yd5M _ _ _ _ _ Decl Lookup).
Qed.
Import Qdx6 Qdx7 Qdx8.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition buckets lo hi d:=List.fold_left(take[]) (List.app(List.firstn 4 compact_tree) [Row 12 "merkleize" [top;(lo,hi);(0,8);top]]) (economical,[Ylvo lo d;log_row]).
Lemma Ylvq F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->good F(buckets lo hi d).
Proof.
intros A B C;unfold buckets;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[exact(Ylvp F lo d A B C)|constructor;[exact(YllN F)|constructor]]].
Qed.
Definition Ylvr:=200000.
Lemma branch F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->
(let z:=buckets lo hi d in exists k,k<=Ylvr/\ known(fst z)(snd z) (strlit "merkleize") [top;(lo,hi);(0,8);top]=Some(k,(0,0))) ->
row_ok F(strlit "merkleize") [top;(lo,hi);(0,8);top] (Ylvr,(0,0)).
Proof.
intros A B C(k&Le&Eq).
destruct(Ylvq F lo hi d A B C)as(G&T).
intros ps p sh Decl s vs M L Sh R r t j E N W.
destruct(known_ok F _ _ G T _ _ _ Eq ps p sh Decl s vs M L Sh R r t j E N W)as(P&Q).
split;[exact(N.le_trans _ k _ P Le)|exact Q].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Ylvr.
Definition Ylvs:row:=(strlit "merkleize",(small_args,(small_price,(0,0)))).
Lemma Ylvt F:row_fine F Ylvs.
Proof.
change(row_ok F(strlit "merkleize") [top;(0,8);(0,8);top] (Ylvr,(0,0))).
intros ps p sh Decl s vs M L Sh R.
assert(C:forall v,ranged(0,8)v->ranged(0,1)v \/ranged(2,2)v \/ranged(3,4)v \/ranged(5,8)v).
{ intros[[w]| |]H;[|left;exact I|left;exact I].
change(inside(0,8)(w2n w))in H;apply Ykco in H;[|lia].
destruct(N.le_gt_cases(w2n w)1)as[H1|H1];[left|right;destruct(N.le_gt_cases(w2n w)2)as[H2|H2];[left|right;destruct(N.le_gt_cases(w2n w)4)as[H4|H4];[left|right]]];cbn[ranged];apply inside_of;cbn[fst snd];lia. }
inversion R as[|? v ? tail H Rest];subst.
inversion Rest as[|? y ? ys H1 T];subst.
destruct(C y H1)as[Y|[Y|[Y|Y]]].
- refine(branch F 0 1 0 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 168625;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 2 2 1 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 146532;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 3 4 2 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 132935;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 5 8 3 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 119338;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
Qed.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof. apply Ykch;exact(Ylvt F). Qed.

Definition tree_state:state2:=(economical,Ylvs::snd QdqT.tree_state).
Lemma compact_good F:good F tree_state.
Proof. split;[apply economical_ok|constructor;[apply Ylvt|exact(proj2(QdqT.compact_good F))]]. Qed.
End Qdx9.

Module QdxA.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Import QdMG QkL QdqM Qdx9.
Local Transparent Yi guestAst.
Lemma vector_decl:YlI(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygo 100);(strlit "heap_release",Ygo 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlHq);(strlit "memzero",YlHq)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YkS0 F).
- exact(YkS1 F).
- exact(YllM F).
- exact(small_good F).
- exact(YlHr F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPj F)).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(Ykci F(strlit "htr_bytes_vector") [top;(0,96);top]500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply Ykco in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlHq;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,Ylvr,after in*;lia|apply R;[unfold small_price,Ylvr,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QbS QcV QdqF Qpw QdqN.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Yds F(YaX fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaX fast_leaves)YllA.
End QdxA.

Module QdxB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdqS QdqI QdqK QdqL QdxA.

Definition selected_call f:prog 64:=Call(Some(None,None))f YSe.
Definition selected_price f:=YdJ(YaX fast_leaves)(selected_call f).
Import ListNotations.
Definition single_fee:N:=Eval vm_compute in 60+List.fold_right N.max 0(List.map(fun f=>match selected_price(strlit f)with Some k=>k|None=>0 end) ["htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
Print single_fee.
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YU3=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YEb w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdJ _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaN YI(selected_call f)s)as(j&J).
destruct(YllI YSe w f YU3 s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(Ykqq YSe w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye6 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w YU3=Some f ->List.In(f,1%nat)YRN ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->Ya s YEb w->Qc9.YbL s request_loop(YllC rg rb single_fee).
Proof.
intros P In Bound;refine(YllD rg rb single_fee(fun u:state 64 F=>Ya u YEb w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(Ykqq YSe w f _ a Ka P)in E.
refine(YkpY YRN f YSe i_key(Var Local Ykqf)32 1(fun u=>Ya u YEb w)YkpR In(proj2 QdNn.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybk YEb(counted_call f YSe i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YkpZ _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=YllC rg rb single_fee.
Definition Ylvu {F}(s:state 64 F):=exists c,c<=4/\Ya s YEb(n2w c).
Lemma request_loop_work {F}(s:state 64 F):mapped s->Ylvu s->Qc9.YbL s request_loop dispatch_loop_cost.
Proof.
intros M(c&B&K).
assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exact(one_kind(n2w 0) (strlit "htr_deposit")eq_refl YkqY ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl YkqZ ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykqa ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykqb ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykqc ltac:(vm_compute;discriminate)s M K).
Qed.
End QdxB.

Module QdxC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ QU QpD QxH.
Import Ast.

Local Opaque Yi evaluate source_work.
Definition keyed {F} k w p n:=forall s:state 64 F,mapped s->Ya s k w->YbL s p n.
Lemma Ylvv {F} k w c a b x sh f args tail:
@Yds F c->c f=Some a->x<>k->@keyed F k w tail b->
@keyed F k w(DecCall x sh f args tail) (YI(DecCall x sh f args tail)+(a+b)).
Proof.
intros Env Price Ne Rest s M K.
apply QdZM.bound_call_args;[exact M| |].
- intros vs p ls rt A L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q ret]]|]eqn:D;[|discriminate].
destruct(andb _ _);[|discriminate];injection L as<- _ _.
intros r t j;exact(Env _ _ _ _ _ D Price(set_locals ls(dec_clock s))r t j M).
- intros v u Mu;apply Rest;[exact Mu|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
Lemma Ylvw {F} k w b x sh e tail:
x<>k->@keyed F k w tail b->
@keyed F k w(Dec x sh e tail) ((1+operand_steps e)+b).
Proof.
intros Ne Rest s M K r t j E G W;refine(YqP _ _ _ _ _ _ _ _ _ _ E G W).
intros v _ u o h;apply Rest;[exact M|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
End QdxC.

Module QdxD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ QU QpD QxH.
Import Ast.

Import QcV QdxB QdxC QdNn QdxA QdwV QOZ.

Local Opaque Yi evaluate source_work.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaX fast_leaves)Ykqr with Some n=>n|None=>0 end.
Print list_fee.
Lemma list_work {F} c:c<=4->@keyed F YEb(n2w c)Ykqr list_fee.
Proof.
intro C.
assert(Weaken:forall b,@keyed F YEb(n2w c)Ykqr b->b<=list_fee->@keyed F YEb(n2w c)Ykqr list_fee).
{ intros b Q B s M K r t j E G W;exact(N.le_trans _ _ _(Q s M K r t j E G W)B). }
eapply Weaken.
- unfold Ykqr;cbn[Yh guestFn_htr_request_list body].
eapply Ylvv;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylvv;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylvw;[discriminate|].
intros s M K;eapply YGU;[exact M| |].
+exact(request_loop_work s M(ex_intro _ c(conj C K))).
+eapply Ye6;[exact fast_sound|vm_compute;reflexivity].
- vm_compute;discriminate.
Qed.
End QdxD.

Module QdxE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ QU QpD QxH.
Import Ast.

Import QdNn QdwV QOZ.

Local Opaque Yi evaluate source_work.
Section Sites.
Variable list_fee:N.
Hypothesis list_work:forall {F} c,c<=4->forall s:state 64 F,mapped s->Ya s YEb(n2w c)->YbL s Ykqr list_fee.
Import lemmas.
Definition Ylvx(p:prog 64):option N:=match p with
|panLang.Call(Some(None,None))f(Const w::_) =>
if bool_decide(f=strlit "htr_request_list")then
if w2n w<=? 4 then Some(YI p+list_fee)else None else None
|_=>None end.
Lemma Ylvy {F} p n:Ylvx p=Some n->@Ycm F YI p n.
Proof.
destruct p;try discriminate;unfold Ylvx.
repeat match goal with|- (match ?x with _=>_ end) =_ ->_=>destruct x eqn:?;try discriminate end.
intro H;injection H as<-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true|- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _<=? 4)=true|- _=>apply N.leb_le in L end.
intros s r t k M;refine(Ylv6 _ _ _ _ M _ r t k).
intros body ls rt(vs&Args&Look&_);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>
destruct(QdNi.YkpK _ _ _ _ _ _ _ _ 0%nat YEb One w QdNo.Ykqx Look eq_refl(QdNi.YkpC s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> &K);
refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.

End Sites.
End QdxE.

Module QdxF.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr QJ QU QpD QxH.
Import Ast.

Import QcV QdxB QdxC QdNn QdxA QdwV QOZ.

Local Opaque Yi evaluate source_work.
Import QdxD.
Import lemmas.
Import QdxE.
Definition total_requests:=Eval vm_compute in match call_site_quote(Ylvx list_fee) (YaX fast_leaves)QdNo.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Ycm F YI QdNo.requests total_requests.
Proof. refine(Yaak(Ylvx list_fee) (Ylvy list_fee(@list_work))_ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QdxF.

Module QdxG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdxA.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YllC g b)(YdJ(YaX fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YRN ->List.nth_error args j=Some YllB ->
leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Ycm F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdJ _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(YllD g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye6 _ fast_sound _ _ Q a x y i Ma).
- apply(YkpY YRN f args i_key(Var Local Ykqf)32 j);[exact YkpR|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YkpZ _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
End QdxG.

Module QdxH.

Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqG.


Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR Qdqa Qdqb QdqF QdxA QdxF Qlh Qau Qaj.
 
Import QdxG.
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some Qdx5.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaX fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):YiY root start(YaX fast_leaves).
Proof. intros f ps p sh n D Q;apply Yfi;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:Qdx5.funded start.
Lemma tx_loop_reached:Yb2 QG.entry_call start YlmI Qdx5.fee.
Proof. exact(Qdx5.Ylvn start Ms Base Fund). Qed.
Lemma payload_reached:Yb2 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YWx _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=Qdx5.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Yfi;change(leaf_loop_fee(Ykqj YlmJ) (loop_part YlmJ)=Some price)in P.
exact(root_loop(Ykqj(site Ykqi payload))_(Ykqk(site Ykqi payload))_ price YkqX(proj2(proj2(proj2 Ykql)))P).
Qed.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:YiY QG.entry_call start(YaX thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaX,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykr6 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Yfi,requests_work. }

apply Yfi;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match YdJ(YaX thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:forall input ctxt s0 k,
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
Qdx5.funded(set_clock k s0) ->Yb2 QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D Fund.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as B.
refine(YNN _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B Fund)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.


Print thin_payload_fee. Print thin_merkle.
End QdxH.

Module QdxI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "nodedb_build") &&bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(YaG transaction_array_mark YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site transaction_array_mark YJe a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached QG.entry_call s p u ->
Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaG transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaG transaction_array_mark Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT transaction_array_mark Yje array_init_exclusion YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QdxI.

Module QdxJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QdxI.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->
exists d c,reached root start Ygn d/\evaluate(Ygn,d)=(None,c) /\reached YnH c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygn YnH).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers Ygn _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdxJ.

Module QdxK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe QdxJ QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:
mapped c ->Ya c(strlit "si")si ->YaJ low(globals c) ->
reached YnH c p u ->transaction_array_mark p=true ->
exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\
low<=w2n root/\Yo h(Yab root(n2w 32)) /\w2n root+32<=w2n(Yab root(n2w 32)) /\
w2n(Yab root(n2w 32))<=w2n Yz/\reached YnH c payload_hash_call h/\
evaluate(payload_hash_call,h)=(None,t) /\reached Ya1k t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold YnH in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaT _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdT st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yab root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached YnH c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YP _ _ C _ _ Here).
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaT _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QdxK.

Module QdxL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe QdxJ QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN.
Example post_decoder_floor_checks:
excludes_site YlQ Yl2 YnH=true/\
YjS[]YnH=true/\YhI YnH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->
YaJ low(globals c) ->reached YnH c p u ->transaction_array_mark p=true ->
YaJ low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(Ym9 YnH c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YnH c q y C NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->
exists d c base,reached QG.entry_call(set_clock k s0)Ygn d/\evaluate(Ygn,d)=(None,c) /\
reached YnH c p u/\ Yo d base/\ let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Ya c(strlit "si")si/\memory c si=panSem.Word(Yab si(n2w 96)) /\
memory c(Yab si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\
w2n si+96<=w2n array/\w2n(Yab si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc33 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc3H input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yo in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yo in Arr;rewrite Arr in H;injection H as<-.
unfold Yc3D in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc39 in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End QdxL.

Module QdxM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn Qdx5.
End QdxM.

Module QdxN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp.

Import QaIr QaIs QaIt QaIu Qdx5 QdxM QaIv QaIq.
End QdxN.

Module QdxO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaLL Qdx5 QdxN QaUf.
End QdxO.

Module QdxP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QdxI.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->
exists d c,reached root start Ygn d/\evaluate(Ygn,d)=(None,c) /\reached root start YnH c/\reached YnH c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygn YnH).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers Ygn _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdxP.

Module QdxQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.

Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QdxI.
Definition attempt_mark(p:prog 64):=match p with
|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers")
|_=>false end.
Definition Ylvz f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example attempt_excluded_callers:forallb(YaG attempt_mark Ylvz)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->
exists d c,reached root start Ygn d/\evaluate(Ygn,d)=(None,c) /\reached root start YnH c/\reached YnH c p u.
Lemma crosses_sequence a b:excludes_site attempt_mark Ylvz a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygn YnH).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers Ygn _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|];split;[eapply reached_child;[exact At|eapply seq_right_run;eassumption]|eassumption].
Qed.


Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe QdxJ QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.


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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QdxK QdxI QaLL QaIv QaII QdxL QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUh QdxO QdxP Qdx5 QdxI Qau Qaa.
End QdxQ.

Module QdxR.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QdxK QdxI QaLL QaIv QaII QdxL QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygn d ->evaluate(Ygn,d)=(None,c) ->
reached YnH c p u ->transaction_array_mark p=true ->Yo d base ->
let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in
memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->
exists t,reached Ya1k t p u/\mapped t/\Y8 t/\Yb4 t Yc8 Yc7 YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaJ(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciD input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)
as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yak _ _ Post YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciG h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciE _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3H input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
destruct(YciW start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc33 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YQ _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YxT _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End QdxR.

Module QdxS.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->
reached q s p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->
forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Yfb;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
excludes_site transaction_array_mark outside_array_callers handler=true ->
forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Yfb;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->
transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->
forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply Yfb;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QdxS.

Module QdxT.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS.
Local Transparent Yi.
Lemma forwards_attempt_l1:forwards_attempt_input(Yh guestFn_attempt_l1).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_here|reflexivity].
Qed.
Lemma forwards_attempt_l2:forwards_attempt_input(Yh guestFn_attempt_l2).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l1|reflexivity].
Qed.
Lemma forwards_attempt_l3:forwards_attempt_input(Yh guestFn_attempt_l3).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l2|reflexivity].
Qed.
Lemma forwards_attempt_l4:forwards_attempt_input(Yh guestFn_attempt_l4).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l3|reflexivity].
Qed.
Lemma forwards_attempt_l5:forwards_attempt_input(Yh guestFn_attempt_l5).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l4|reflexivity].
Qed.
Lemma forwards_attempt_l6:forwards_attempt_input(Yh guestFn_attempt_l6).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l5|reflexivity].
Qed.
Lemma forwards_attempt_l7:forwards_attempt_input(Yh guestFn_attempt_l7).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l6|reflexivity].
Qed.
Lemma forwards_verify_stateless_new_payload:forwards_attempt_input(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply forwards_decl;[discriminate|]).
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l7|reflexivity].
Qed.
Lemma forwards_verify_call:forwards_attempt_input Ya1k.
Proof.
eapply forwards_binding with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End QdxT.

Module QdxU.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS QY QcX QQ7 QdR.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:
attempt_body=Dec(strlit "pl")One(Ykn(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:
reached attempt_body s p u ->transaction_array_mark p=true ->
Ya s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(Yg0 _ _ _ H)as(ptr& ->);
pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w 0)Si)H)as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaS|apply Yat;[discriminate|exact Si]]].
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
End QdxU.

Module QdxV.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS QY QcX QQ7 QdR QdxU QoV.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers")
[Ykn(strlit "si")72;Ykn(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YLZ _ _ _ _ _ _ _ E)as(Test&_).
destruct(YOa _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:
lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->
pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:
code s=Yi ->Ya s(strlit "si")si ->
reached attempt_validation s p u ->transaction_array_mark p=true ->
exists arr n en mid ret,
Yj s si 72=panSem.Word arr/\Yj s si 80=panSem.Word n/\w2n n<=256/\
code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Ykn(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykn(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yg0 _ _ _ A)as(arr& ->);destruct(Yg0 _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E)as(v&V&Le);
change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(Ymk _ _ _ _(Ybd _ _ _ _ Si)A)|].
split;[exact(Ymk _ _ _ _(Ybd _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End QdxV.

Module QdxW.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS QY QcX QQ7 QdR QdxV Qad Qow Qdd QaG Qag Qbg QaP QQ QaK QBb QaHH QcS QmP QrC Qay QcD QaHI Qiw QU5 QaHJ QaHK Qhq Qa7g Qa1C QaB QaZ Qa0b Qav Qaw.
Import Parameters.
Import QaHL QZ.
Import Q3F QaHM QaHN Qc5 QfE QaB QfI Qa3 ProtectedGlobal QaP Qay QFQ Qab Qa1 Qam.
Import alignment.
Import QaHO QS5 QaHP QtG Qdl QaHQ QaD Qag QaHR QdxU QdxV QaVh QZ QaS Qan Qj2 Qah Qcb.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys:
keeps_key(strlit "keccak_st")YSE headers_body&&
keeps_key(strlit "keccak_pad")YSE headers_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:
mapped s ->Y8 s ->YaJ(N.max(w2n si+96)(w2n pl+136))(globals s) ->
Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->
reached QdxU.attempt_validation s p u ->transaction_array_mark p=true ->
exists v,reached headers_after v p u/\mapped v/\Y8 v/\
Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\
YaJ(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O) (other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaL en hp fp sp)by(unfold YaL;rewrite G;exact P).
pose proof(fun a L R Top=>YcmD en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YQ _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yap _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|
split;[exact(eq_trans(Yap _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QdxW.

Module QdxX.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QdxK QdxI QaLL QaIv QaII QdxL QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QdxR QdxS QdxT QdxU QdxV QdxW.
Theorem installed_after_headers input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->
exists base v,let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in
reached headers_after v p u/\mapped v/\Y8 v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\
memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaJ(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc8) /\
FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc7) /\ w2n YG<=w2n si<=w2n pl/\
exists d c,reached QG.entry_call(set_clock k s0)Ygn d/\evaluate(Ygn,d)=(None,c) /\Yo d base/\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)
as(t&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:Y8 b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaL;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaJ(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w Yc8 Yc7 Mb Ab Fb Siv Plb Ob
ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc8));rewrite Gl;exact St)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc7));rewrite Gl;exact Pad)
As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End QdxX.

Module QdxY.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS QY QcX QQ7 QdR QdxV QaNN Qak Qwg QoV.


Definition payload_gas_suffix:=match headers_after with
|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:
code s=Yi ->excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u ->transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.












Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):
evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
End QdxY.

Module QdxZ.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS QY QcX QQ7 QdR QdxV QaNN Qak Qwg QoV QdxY QaVx Qae.
Definition gas_limit_args:= [Ykn(strlit "pl")88;Ykn(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:
code s=Yi ->Ya s(strlit "pl")pl ->Yj s pl 88=panSem.Word limit ->
reached payload_gas_suffix s p u ->transaction_array_mark p=true ->
exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\5000<=w2n limit/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeq _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(Ykn(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];
destruct(eval s(Ykn(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yg0 _ _ _ A)as(lim& ->);destruct(Yg0 _ _ _ B)as(parent& ->).
pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w 88)P)A)as L;change(Yj s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as<-.
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Ycmd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Ycmd,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Ycmj en mid parent rv C eq_refl Body)as Data;
assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(Ycmd,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by
(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);
pose proof(Ycmg en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YcQj _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(Ycmd,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QdxZ.

Module Qdxa.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdxJ QdxI Qax Qaa Qk2 Qab Qtw Qbl Qbx QdxS QY QcX QQ7 QdR QdxV QaNN Qak Qwg QoV QdxY.
Definition layout_view {F} (s:state 64 F)l g:=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,
code s=Yi ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v&V&H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X Keep Next F s u p C R Mark;destruct(array_suffix _ _ _ _ _ C X R Mark)as(z&E&Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v&V&H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma layout_global k e b:(k=strlit "block_hashes" \/k=strlit "block_hashes_n") ->gas_layout_path b ->gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply layout_prefix;[reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as<-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_guard a b:excludes_site transaction_array_mark outside_array_callers a=true ->is_raise_guard a=true ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(YcQn _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,QdxU.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End Qdxa.

Module Qdxb.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QdxK QdxI QaLL QaIv QaII QdxL QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QdxR QdxS QdxT QdxU QdxV QdxW QdxX QdxY QaVw QdxZ Qdxa.
Theorem Ylw0 input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->
transaction_array_mark p=true ->Yo u array ->
exists base b,let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in
reached db_bindings b p u/\mapped b/\Y8 b/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\
YaJ(N.max(w2n si+96)(w2n pl+136))(globals b) /\
FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc8) /\
FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc7) /\w2n YG<=w2n si<=w2n pl/\
Yj b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input/\
exists d c,reached QG.entry_call(set_clock k s0)Ygn d/\evaluate(Ygn,d)=(None,c) /\Yo d base/\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(installed_after_headers input ctxt s0 k p u array D Path Mark Arr)
as(base&h&Rest&M&Arena&Si&Pl&Obj&Raw&Floor&St&Pad&Order&d&c&Site&Dec&Hp&Saved).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(Yll _ _ _ _ R),(Yll _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(Ycmc input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yj v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yj in*;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp&_&Span&Hi);
rewrite Yq by(change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b&Rb&Mb&Gb&Pb&Min&Db&Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(Yll _ _ _ _ Rb),(Yll _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaL;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yj in*;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qdxb.

Module Qdxc.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG QdxI QaVy Qbl Qbx.
Definition Ylw1:=QdxI.transaction_array_mark.
Definition db_off:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example db_unique_check:
forallb(YaG Ylw1 db_off)(functions guestAst)=true/\
YeZ(fun p=>negb(separated Ylw1 db_off p))QG.entry_call=[] /\
YdYf Ylw1 db_off db_bindings=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma Ylw2 {F}(s t:state 64 F):code s=Yi ->reached db_bindings s db_bindings t ->s=t.
Proof.
intros C Path;destruct db_unique_check as(Closed&_&Safe).
destruct(Ya2 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdYh _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaT _ _ Closed _ _ _ _(Yfb _ _ _ _ C Child)Off Tail);discriminate.
Qed.
End Qdxc.

Module Qdxd.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG QdxI QaVy Qbl Qbx Qdxc QFN.
Definition pre_tx f:=negb(bool_decide(f=strlit "execute_block" \/f=strlit "process_transaction")).
Definition watch:=QFN.transaction_array_mark.
Lemma Ylw3:
forallb(cut_entry Ylw1 watch pre_tx)(functions guestAst)=true/\
Ye7 Ylw1 watch pre_tx QG.entry_call=true/\
YeZ Ylw1 QG.entry_call=[db_bindings].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdxd.

Module Qdxe.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG QdxI QaVy Qbl Qbx Qdxc Qdxd Qf9.
Definition Ylw4:=Yh guestFn_nodedb_build.
Definition Ylw5(p:prog 64):=match p with
|Dec k _ _(Seq(While _ _) (DecCall t _ f _ _))=>bool_decide(k=strlit "cap") &&bool_decide(f=strlit "htab_new")
|_=>false end.
Definition Ylw6 f:=db_off f&&negb(bool_decide(f=strlit "nodedb_build")).
Definition Ylw7 f:=negb(bool_decide(f=strlit "nodedb_build")).
Lemma Ylw8:
forallb(cut_entry Ylw1 Ylw5 Ylw7)(functions guestAst)=true/\
Ye7 Ylw1 Ylw5 Ylw7 QG.entry_call=true/\
Ye7 Ylw1 Ylw5 Ylw7 Ylw4=false/\
forallb(YaG Ylw5 Ylw6)(functions guestAst)=true/\
YdYf Ylw5 Ylw6 Ylw4=true/\
excludes_site Ylw5 Ylw6 YcQP=true/\Ylw5 Ylw4=true.
Proof. repeat split;try(vm_compute;reflexivity). Qed.
Lemma Ylw9 {F}(s t:state 64 F):code s=Yi ->reached Ylw4 s Ylw4 t ->s=t.
Proof.
intros C Path;destruct Ylw8 as(_&_&_&Closed&Safe&_&Hit).
destruct(Ya2 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdYh _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaT _ _ Closed _ _ _ _(Yfb _ _ _ _ C Child)Off Tail);congruence.
Qed.
Lemma YlwA {F}(start u:state 64 F):
code start=Yi ->reached QG.entry_call start Ylw4 u ->
exists b,reached QG.entry_call start db_bindings b/\reached db_bindings b Ylw4 u.
Proof.
intros C At;destruct Ylw8 as(Check&Init&Bad&_).
destruct(Yfm _ _ _ Check _ _ _ _ C Init Bad At)as(q&b&Mark&Seek&Next).
pose proof(Yc5 Ylw1 _ _ _ _ C Seek Mark)as Z;rewrite(proj2(proj2 Ylw3))in Z;destruct Z as[<-|[]].
exists b;auto.
Qed.
End Qdxe.

Module Qdxf.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfG Qa09.
Lemma capacity_test_value {F}(s:state 64 F)n cap:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s Ya4Y=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ya4Y YO8 Yh guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap<? 2*n+2);reflexivity.
Qed.
Theorem YlwB {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->
Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->ceiling<dimword 64 ->(exists j:N,w2n cap=2^j) ->evaluate(YO8,s)=(None,t) ->
exists final,Ya t(strlit "cap")final/\2*n+2<=w2n final<=ceiling/\(exists j:N,w2n final=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max Fits;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap ->Len Cap Hi Pow Run;change(evaluate(While Ya4Y(Ya4R(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(Ya4S(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yat;[discriminate|exact Len]|apply YaS| | |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
destruct Pow as(j&P);exists(j+1);change(w2n(n2w(w2n cap*2):word 64)=2^(j+1));rewrite w2n_n2w,N.mod_small by lia;rewrite N.pow_add_r,<-P;reflexivity.
- injection Run as<-;exists cap;auto 6.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa Qdz QfB QcN Qlt QeT Qqr QhN QpF Qg0 QZ Qad QaH Qae QY Qa1 QfE QaEe QaEf Qbc Q3F QaO Qsw Qex Qcb Qul QaEh Qay Qa0B.
Import Parameters.
Import Qgf QSe QaNB Qa09 QfG QaEo.
Lemma YlwC {F}(s t:state 64 F)n:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(YO8,s)=(None,t) ->
exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296/\(exists j:N,cap=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(YlwB s t n(n2w 4)4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(exists 2;reflexivity)E)as(w&Out&Bounds&Len).
exists(w2n w);rewrite n2w_w2n;auto.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNA QaNC QaEi Qaw Qad Qae QZ Qa0B Qa3 QiZ QN Qa0 Qbf QaND QfG QaB Qag.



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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe.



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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEe Qad Qav.
End Qdxf.

Module Qdxg.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ Qdtz QaHV QaHW QpD QMG Qc9 QGz.
Import extra.
Import Qc7 Qg1 Qat QaNC QaND Qdxf Qdu0 QJ Qag QaEe Qae Qav Qad.
Lemma YlwD {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F ->Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
QJ.entry_call s f args body ls ret ->let entry:=set_locals ls(dec_clock s)in Qc9.YbL entry body a/\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post v u) ->
(forall(u:state 64 F)v,mapped u ->post v u ->Qc9.YbL(set_var key v(set_locals(locals s)u))tail b) ->
Qc9.YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _)eqn:Ar;[|injection W as<-;lia];destruct(clock s=?0)eqn:Tick;[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
lazymatch entry with set_locals ?ls _=>assert(Site:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|];split;[unfold lookup_code;rewrite(proj1 M),L,Ar;reflexivity|apply N.eqb_neq;exact Tick]);destruct(call ps body ret ls eq_refl Site)as[paid returns]end;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
clear Ar Args Tick.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaN YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;
pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.
 
Lemma YlwE {F}(s:state 64 F)tab keys nodes order cap n:
sourceBase<=w2n tab ->2*n+2<=cap ->
YKP s tab keys nodes order cap 0 ->(exists j:N,cap=2^j) ->n<=1048575.
Proof.
intros Low Enough Index(j&Pow).
destruct Index as[(_&_& (( (A&B&C) &D&E&_) &_))|(pos&next&_&Bound&_)];[|lia].
change(w2n order+(cap+1)*8<=2952790016)in C.
change(2701131776<=w2n tab)in Low.
destruct(N.lt_ge_cases j 22)as[L|H].
- assert(2^j<=2^21)by(apply N.pow_le_mono_r;lia);lia.
- assert(2^22<=2^j)by(apply N.pow_le_mono_r;lia);lia.
Qed.
Theorem YlwF {F}(s:state 64 F)tab n:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yz ->w2n tab mod 8=0 ->
Ya s(strlit "n")(n2w n) ->n<1073741824 ->
YbL s(Yh guestFn_nodedb_build)returning_price.
Proof.
intros M Hp Range Al Nn Small r t k E Nt W;change(k<=db_count_price 1048575);unfold db_count_price.
apply(YqP(strlit "cap")One(panLang.Const(n2w 4)) (Seq YO8 Ya6C)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(Yzh YO8 Ya6C en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@Yc2Y F en o u h M).
- intros mid Made;pose proof(YQ _ en _ _ Made M)as Mm.
destruct(YlwC en mid n ltac:(unfold en;apply Yat;[discriminate|exact Nn])
ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap&Cp&Bounds&Pow&Fixed).
pose proof(Yf5(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YO8 eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yo mid tab)by(unfold Yo;rewrite G;exact Hp).
apply(YlwD _ _ _ _ db_iter _ _ mid(fun _ _=>n<=1048575));[exact Mm| |].
+intros ps b sh ls D(vs&Args&Look&_);split.
*intros o u h;exact(Yc2d _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
*intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in*end.
destruct(YcQH c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)
as(_& (keys&nodes&order&Index) &_).
exact(YlwE u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow).
+intros u val Mu Bound o z h Run Ok Work.
pose proof(counted_database_iter(set_var(strlit "t")val(set_locals(locals mid)u)) (n2w n)Mu ltac:(apply Yat;[discriminate|exact Fixed])o z h Run Ok Work)as Cost.
rewrite w2n_n2w,N.mod_small in Cost by(change(n<18446744073709551616);lia).
refine(N.le_trans _ _ _ Cost _);unfold db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Bound.
Qed.
End Qdxg.

Module Qdxh.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 Qdu0 QY QQ7 QcX QJ Qa0B.
Definition witness_database_args off:=[Ykn(strlit "si")off;Ykn(strlit "si")(off+8)].
Import Qdxg Qad Qdu0 QaNG Qae Qav Qa3K.
Import alignment.
Theorem YlwG {F}(s:state 64 F)si off n p ls rt high st pad out:
Ysp s high st pad out ->
mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
Qc9.YbL(set_locals ls(dec_clock s))p returning_price.
Proof.
intros((tab&fp&sp& (Hp&_) &Base&Limit&A0&B0&C0&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out)M Si Cell Small(vs&Args&Look&Fuel);rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Ykn(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykn(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yg0 _ _ _ B)as(count& ->).
pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;
destruct(_&&_)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch goal with|- Qc9.YbL ?entry _ _=>set(en:=entry)in*end.
assert(Count:Ya en(strlit "n")(n2w n))by reflexivity.
exact(YlwF en tab n M Hp(conj Base Cap)Al Count Small).
Qed.
End Qdxh.

Module Qdxi.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe QaNF Qa3K QbK Qav Qgh QlA QaS Qdo Qa3 Qc2 QaNG QaNH QFN Qfq Qbl Qax Qdxe Qdu0 Qdxc QaVy Qf9 Qbx Qaf Qdxh.
Lemma witness_step {F}(s u:state 64 F)off key q si n high st pad out:
mapped s ->Ysp s high st pad out ->Ya s(strlit "si")si ->
Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s Ylw4 u ->
YbL u Ylw4 returning_price \/exists pc ls rt ret t,
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\
reached q(set_var key ret(set_locals(locals s)t))Ylw4 u.
Proof.
intros M W Si Cell Small At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(a&x&Edge&Tail)];[discriminate Bad|].
pose proof(Yfb _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>
pose proof(YlwG s si off n pc ls rt high st pad out W M Si Cell Small H)as Cost;
destruct H as(v&A&Look&_);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate]end.
rewrite<-(Ylw9 _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem YlwH {F}(s u:state 64 F)si n m high st pad out:
mapped s ->Ysp s high st pad out ->Ya s(strlit "si")si ->
Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(YcQB(strlit "nodedb"))s Ylw4 u ->YbL u Ylw4 returning_price.
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(witness_step s u 40(strlit "nodedb")_ si n high st pad out M W Si N0 N1 Path)as[Done|(pc&ls&rt&ret&t&Site&Run&Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQO s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(witness_step b u 56(strlit "codedb")_ si m high st pad out Mb Wb Sib Code M1 Rest)as[Done|(q&ls2&rt2&rv&last&Call&End&Tail)];[exact Done|].
destruct Ylw8 as(_&_&_&Closed&_&Off&Hit).
pose proof(YP _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YQ _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaT _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
End Qdxi.

Module Qdxj.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QaHx QFN QaLL QaIv QaII QaHv QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaVl QaHE QaVm QaHF QaHG QaVi QaVn QaNO QaVw QaUo Qdxb QaNG Qf9 QQb QaHC Qaj Qau QaN9 Qk2 QaHb QaVy Qbk QdE Qb0 Qdxd QdxI Qdxi Qdxe Qdu0 Qdxc QJ.
Theorem YlwI input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->
Yb2 QG.entry_call(set_clock k s0)Ylw4 returning_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in*.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(YlwA start u(proj1 Map)Visit)as(caller&Entry&Rest).
destruct(QdxI.transaction_array_heap start caller db_bindings Map(Yae _ _ _ D)eq_refl Entry)as(array&Arr&_).
destruct(Qdxb.Ylw0 input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)
as(base&b&Self&Mb&Ab&Sb&Pb&Floor&St&Pad&Order&Limit&Min&d&c&Site&Dec&Hp&Save).
pose proof(Ylw2 b caller(proj1 Mb)Self)as<-;change(reached(YcQB(strlit "nodedb"))b Ylw4 u)in Rest.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
set(high:=N.max(w2n si+96)(w2n pl+136))in*.
assert(A:w2n si+96<=high)by apply N.le_max_l.
assert(B:w2n pl+136<=high)by apply N.le_max_r.
assert(Fit:high<dimword 64)by(destruct Floor as(h&_&U&L);change(w2n Yz)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(YcEs(set_clock k s0)d Ygn M(Yae _ _ _ D)eq_refl Site)as(out&Init&_&hp&H&Below&_).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
destruct(YcEs(set_clock k s0)b db_bindings M(Yae _ _ _ D)eq_refl Entry)as(ptr&Same&Out&_).
rewrite Init in Same;injection Same as<-.
destruct(Yc14 input ctxt s0 k d c D Site Dec)as(h&sc&Ptr&en&last&ret&_&_&_&_&_&_&_&_&_&Span&_).
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;fold si in Span.
assert(Counts:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->
exists n,Yj b si(off+8)=panSem.Word(n2w n) /\n<1073741824).
{ intros name off Choice;destruct(Ycik input ctxt s0 k d c base name off Choice D Site Dec Hp)as(n&H&Nn).
fold si in H;exists n;split;[|exact Nn];unfold Yj;rewrite Save;[exact H| |];
destruct Choice as[(_& ->)|(_& ->)];rewrite Yq by lia;lia. }
destruct(Counts(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as(n&N0&N1).
destruct(Counts(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as(m&M0&M1).
assert(W:Ysp b high Yc8 Yc7 out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).

exact(YlwH b u si n m high Yc8 Yc7 out Mb W Sb N0 N1 M0 M1 eq_refl eq_refl
ltac:(change(2701132360<=w2n si);change(w2n YG)with 2701132496 in Order;lia)
ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End Qdxj.

Module Qdxk.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qbl Qbx Qdqb QaIk QaIn Qaa.
Import words.
Import QQ.
Definition towards {F} p(s:state 64 F):=exists u,reached p s Y4h u.
Lemma YlwJ {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->towards p s ->False.
Proof.
intros M A(u&H);pose proof(YaT _ _ hash_exclusions _ _ _ _ M A H)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
Lemma YlwK {F} p(s:state 64 F):towards p s ->YlmN p=false ->exists q t,child_run p s q t/\towards q t.
Proof.
intros(u&H)A;destruct(Ya2 _ _ _ _ H)as[(-> &_)|(q&t&C&T)].
- rewrite tx_loop_body_marked in A;discriminate.
- exists q,t;split;[exact C|now exists u].
Qed.
Lemma YlwL {F} p q(s:state 64 F):code s=Yi ->no_hash p=true ->towards(Seq p q)s ->
exists t,evaluate(p,s)=(None,t) /\towards q t.
Proof.
intros M A H;destruct(YlwK _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exfalso;exact(YlwJ _ _ M A T)|eauto].
Qed.
Lemma YlwM {F} p q(s:state 64 F):code s=Yi ->no_hash q=true ->towards(Seq p q)s ->towards p s.
Proof.
intros M A H;destruct(YlwK _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exact T|exfalso;exact(YlwJ _ _(Yfb _ _ _ _ M C)A T)].
Qed.
Lemma dec_to {F} k sh e q root(start s:state 64 F):reached root start(Dec k sh e q)s ->towards(Dec k sh e q)s ->
exists val,eval s e=Some val/\reached root start q(set_var k val s) /\towards q(set_var k val s).
Proof.
intros R H;destruct(YlwK _ _ H eq_refl)as(a&t&C&T);inversion C;subst;eexists;split;[eassumption|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]].
Qed.
Lemma YlwN {F} k sh f args q root(start s:state 64 F):code s=Yi ->outside_hash f=true ->
reached root start(DecCall k sh f args q)s ->towards(DecCall k sh f args q)s ->
exists vs b ls rt val z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\
towards q(set_var k val(set_locals(locals s)z)).
Proof.
intros M O R H;destruct(YlwK _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;exact(YlwJ _ _(Yfb _ _ _ _ M C) (Yeq _ _ hash_exclusions _ _ _ _ _ _ M E O)T)end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 5 eexists;split;[exact Args|split;[exact Look|split;[eapply reached_child;[exact R|eapply bound_run;exact E]|split;[eassumption|split;[reflexivity|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]]]]end.
Qed.
Lemma call_to {F} f args root(start s:state 64 F):reached root start(panLang.Call(Some(None,None))f args)s ->towards(panLang.Call(Some(None,None))f args)s ->
exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\towards b(set_locals ls(dec_clock s)).
Proof.
intros R H;destruct(YlwK _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 3 eexists;split;[exact Args|split;[exact Look|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]end.
Qed.
End Qdxk.

Module Qdxl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN Qow Qex.
Import alignment.
Import QaHh QaHi QaHj QaFJ Qa6F Qk7 QaHm QaHq QaHr QaHp QaHs Qdxk.
Lemma YlwO {F}root(start s:state 64 F)key e tail n hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
reached root start(DecCall key One(strlit "alloc")[e]tail)s ->
towards(DecCall key One(strlit "alloc")[e]tail)s ->
exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
towards tail b.
Proof.
intros M H Fit Small V At E;destruct(YlwN _ _(strlit "alloc")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with towards _ ?x=>exists x end;split;[exact Here|].
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit Body)).
Qed.
Lemma YNH {F}root(start s:state 64 F)key tail hp:
mapped s ->Yo s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->towards(DecCall(key)One(strlit "heap_mark")[]tail)s ->
exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\Yy b=Yy s/\
towards tail b.
Proof.
intros M H At E;destruct(YlwN _ _(strlit "heap_mark")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qtw.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YQ _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with towards _ ?b=>exists b end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];exact Body.
Qed.
End Qdxl.

Module Qdxm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn Qdx5 Qdxk Qdxl.
Lemma YlwP {F} (origin start s:state 64 F)hp n:
reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc85 s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yz ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->towards Yc85 s->funded origin.
Proof. intros Whole M Site H Lo Hi Nw Cap E.
destruct(YNH payload_hash_body start s(strlit "m2")Yc84 hp(path_mapped _ _ _ _ M Site)H Site E)
as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(YlwO payload_hash_body start b(strlit "roots")(Yc80 "ntx")Yc83(n*32+32)hp Mb Hb Hi
ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc86 b "ntx" n Nb)At Alloc)
as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n;split;[exact(Qaa.Yn _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yz)with 2952790016 in Limit;lia]].
Qed.

Lemma YlwQ {F} root(start s:state 64 F)pl txs n:
reached root start Yc7c s ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
towards Yc7c s ->
exists b,reached root start Yc85 b/\towards Yc85 b/\
Yy b=Yy s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;
destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc87 s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);
rewrite(Yc87 c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaS]|];split;[apply YaS|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End Qdxm.

Module Qdxn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9.
Definition payload_hash_body:=Yh guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(Yc5M op)(emit_field_prefix rest tail)end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage/\
forallb(field_fits 608)payload_static_fields=true/\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qdxk Qdqb QaIh QaIj.
Lemma YlwR {F} root(start:state 64 F)ch width:
mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->Yc5N p=true ->YaJ(w2n ch)(globals st)) ->
forall ops,forallb(field_fits width)ops=true ->forall tail(s:state 64 F),Ya s(strlit "ch")ch ->
reached root start(emit_field_prefix ops tail)s ->towards(emit_field_prefix ops tail)s ->
exists u,reached root start tail u/\towards(tail)u/\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G&Next);
destruct(YlwL(Yc5M op)_ _(YP _ _(proj1 M)_ _ At)ltac:(destruct op;reflexivity)E)as(b&Call&Tail).
assert(Site:reached root start(Yc5M op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp&H&Floor&High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(YxT _ _ _ _ Call))).
destruct(IH Next tail b ltac:(unfold Ya;rewrite L;exact Ch)
ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u&Here&End&Lu&W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem YlwS {F}(start s:state 64 F)ch:
mapped start ->YaJ(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->
Ya s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->towards(payload_chunks_body)s ->
exists u,reached payload_hash_body start payload_extra_stage u/\towards(payload_extra_stage)u/\
locals u=locals s/\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape&Fits&_);rewrite Shape in At,E.
refine(YlwR payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s Ch At E).
intros p st Path Mark;refine(Ym9 payload_hash_body start _(proj1 M)_ Yc5N field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.

Theorem YlwT {F}(start s:state 64 F)ch pl scratch n:
mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->
towards(payload_extra_stage)s ->
exists u,reached payload_hash_body start Yc7c u/\towards(Yc7c)u/\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape&Good&_);rewrite Shape in At,E.
destruct(YlwL Yc7b _ _(YP _ _(proj1 M)_ _ At)eq_refl E)as(z&Call&End).
assert(Here:reached payload_hash_body start Yc7b s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc7f start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp&H&Low&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yak _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(Yc7g s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(YxT _ _ _ _ Call))as L.
destruct(YlwR payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Yc7e;rewrite Mark;reflexivity)
Yc7d Good Yc7c z ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)
as(u&Next&Body&Lu&Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yq;lia.
Qed.
End Qdxn.

Module Qdxo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIu Qdxk Qdxl Qdxn.
Theorem YlwU {F}(s:state 64 F)hp pl out scratch n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->towards payload_hash_body s ->
exists u,reached payload_hash_body s Yc7c u/\towards Yc7c u/\
Ya u(strlit "pl")pl/\Ya u(strlit "ch")hp/\Ya u(strlit "out")out/\w2n hp+608<=dimword 64/\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(dec_to(strlit "raw")One(Yc7a 0)Yc8X payload_hash_body s s(reached_root _ _)Run)
as(v&_&Site&Alloc).
set(b:=set_var(strlit "raw")v s)in*.
set(sz:=Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)]:exp 64).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[sz]payload_chunks_body).
destruct(YNH payload_hash_body s b(strlit "mark")alloc hp M H Site Alloc)
as(a&A&Ma&La&Da&AllocRun).
assert(Ha:Yo a hp)by(unfold Yo;rewrite(f_equal snd Da:globals a=globals b);exact H).
destruct(YlwO payload_hash_body s a(strlit "ch")sz payload_chunks_body 608 hp Ma Ha Hi ltac:(vm_compute;reflexivity)eq_refl A AllocRun)
as(c&At&Mc&Lc&Mem0&_&Lim&_&Body).
assert(Mem:memory c=memory b)by exact(eq_trans Mem0(f_equal fst Da)).
assert(Fit:w2n hp+608<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 608)));lia).
assert(Ch:Ya c(strlit "ch")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Vars:forall x w,strlit "ch"<>x ->strlit "mark"<>x ->Ya b x w ->Ya c x w).
{ intros x w X Y Z;unfold Ya;rewrite Lc,La,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact Z. }
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YlwS s c hp M Floor Fit Ch At Body)as(x&AtX&Bx&Lx&Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yq;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(YlwT s x hp pl scratch n M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)
ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u&AtU&Tail&Lu&W).
exists u;split;[exact AtU|];split;[exact Tail|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros addr Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End Qdxo.

Module Qdxp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp.

Import QaIr QaIs QaIt QaIu Qdx5 QdxM QaIv QaIq Qdxk Qdxm Qdxo.
Lemma YlwV {F}(origin start s:state 64 F) (ch:word 64)pl txs n:
reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->
mapped start ->YaJ(w2n ch)(globals start) ->reached payload_hash_body start Yc7c s ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
towards Yc7c s ->funded origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap E.
assert(Heap:YaJ(w2n ch)(globals s)).
{ refine(Ym9 payload_hash_body start _(proj1 M)_ Yc8F tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(YlwQ payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(YlwP origin start b hp n Whole M Inside Hb ltac:(lia)Hi Bn Cap Run).
Qed.
Theorem YlwW {F}(origin s:state 64 F)hp pl out scratch:
reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
Yc8a(memory s)pl hp scratch ->towards payload_hash_body s ->funded origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &
txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YlwU s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc8b s b hp scratch pl)as Cell1.
exact(YlwV origin s b hp pl txs ntx Whole Lo M Floor At Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)
TCap Body).
Qed.
End Qdxp.

Module Qdxq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaLL Qdx5 QdxN QaUf Qdxk Qdxl Qdxp.
Lemma YlwX {F}(origin s:state 64 F)hp si pl ch scratch:
reached QG.entry_call origin Yc7Q s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->
memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->
Yc8a(memory s)pl hp scratch ->towards Yc7Q s ->funded origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc7K 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc7R s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(YlwW origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YlwY {F}(origin s:state 64 F)ch si out scratch:
reached QG.entry_call origin Y9s s ->2701131776<=w2n ch ->mapped s ->Yo s ch ->w2n ch<=w2n Yz ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YcIx(memory s)si ch scratch ->towards Y9s s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc7Q Yc7P).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YNH Y9s s s(strlit "mark")alloc ch M H(reached_root _ _)E)
as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yo b ch)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(YlwO Y9s s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)
ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)
as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yab ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(YlwM Yc7Q Yc7P c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yak _ _ Keys Y9s s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc7Q c).
{ eapply reached_child;[exact(Qaa.Yn _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(YlwX origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)
ltac:(lia)ltac:(rewrite Mc0;apply(YcIv _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem YlwZ {F}(origin s:state 64 F)si out hp scratch:
reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YcIx(memory s)si hp scratch ->towards payload_hash_call s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YciF _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(YlwY origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End Qdxq.

Module Qdxr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QdxI Qdqb.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->YlmN p=true ->
exists d c,reached root start Ygn d/\evaluate(Ygn,d)=(None,c) /\reached root start YnH c/\reached YnH c p u.
Lemma crosses_sequence a b:excludes_site YlmN outside_hash a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ hash_exclusions _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:YlmN(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ hash_exclusions _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ hash_exclusions q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygn YnH).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ hash_exclusions Ygn _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qdxr.

Module Qdxs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.

Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QdxI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QdxI Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe QdxJ QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.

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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QdxK QdxI QaLL QaIv QaII QdxL QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUh QdxO QdxP Qdx5 QdxI Qau Qaa.

Import Qdxk Qdxl Qdxq Qdxr Qdqb QaIk.
Theorem Ylwa input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Y4h u ->funded(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Qdxr.main_crosses_decoder HostMemory _ start _ u Y4h M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciD input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(YlwO YnH c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))
as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached YnH c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(YlwM payload_hash_call Ya1k h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yak _ _ Post YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yab fin(n2w 32))).
{ pose proof(YciQ start d M(Yae _ _ _ D)At)as Ad.
pose proof(Qau.YbKp d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(YciT _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yo in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(YlwZ start h si fin(Yab fin(n2w 32))scratch(Yn _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yab fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YciE _ _ fin);[lia|exact Layout])Hash).
Qed.
End Qdxs.

Module Qdxt.

Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqG.


Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR Qdqa Qdqb QdqF QdxA QdxF Qlh Qau Qaj.
 
Import QdxG QdxH Qdxs.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YlmI u ->Qdx5.funded start.
Lemma tx_loop_reached:Yb2 QG.entry_call start YlmI Qdx5.fee.
Proof. intros u r t k At;exact(Qdx5.Ylvn start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:Yb2 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YWx _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=Qdx5.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Yfi;change(leaf_loop_fee(Ykqj YlmJ) (loop_part YlmJ)=Some price)in P.
exact(root_loop(Ykqj(site Ykqi payload))_(Ykqk(site Ykqi payload))_ price YkqX(proj2(proj2(proj2 Ykql)))P).
Qed.
Lemma thin_env:YiY QG.entry_call start(YaX thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaX,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykr6 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Yfi,requests_work. }

apply Yfi;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
Yb2 QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as B.
refine(YNN _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>Ylwa input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End Qdxt.

Module Qdxu.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qa3f Qzl Qgq Qa4v Qsj Qyz QGq Qb0 Qwc Qw8 Qij QeM QeO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qlh.
Import Classical_Prop.
Import QduA Qdx3 Qdqj QdxH.


Import Qdx2 Qa4y Qb0.
Definition Ylwb(p:prices)cap n:=covered_starts(fun _ _ s0 k=>
limited(set_clock k s0)cap ->
YanT QG.entry_call(set_clock k s0)(Y0B p) ->
Yb2 QG.entry_call(set_clock k s0)YiK n).
Definition full(p:prices)hashes block:=Qdx3.fast_attempt_rest+hashes+p Init+p Header+block.
Definition cost(p:prices)hashes block:=(1+(p Main+thin_merkle+(full p hashes block+119))).
End Qdxu.

Module Qdxv.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QXQ QdeI QdeS Qdmr.
Definition counted_price m tail:N:=YI YpV+(YI Ye89+(YI YVw+(YI Ye87+
(1+((account_row_price+YI account_loop+(YI account_loop+scan_fee)*m)+tail))))).

Import Qa5i QGZ QGz QbK Qiw QFx QdLt QdpH.
Lemma Ylwc {F}:@YaD3 F account_loop.
Proof. exact(YvZ _ Yatk account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition Ylwd:=Eval vm_compute in counted_price(YDJ 24)wd_tail_cost.
Print Ylwd.
Theorem builder_paid {F} root(start s:state 64 F):
count_at_site root start YVw(strlit "aw") (YDJ 24) ->
YkZ9 root start 0 ->
reached root start YpV s ->mapped s ->has_heap s ->Y8 s ->
Yfx account_rate s YpV Ylwd.
Proof.
intros Ac Out At M H A.
change Ylwd with(counted_price(YDJ 24)wd_tail_cost);unfold counted_price.
pose proof(reached_root YpV s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI YpV)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Ye89))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold Ye89 in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(Yn _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YI YVw)with(YI(Dec(strlit "cap")One(Ye7z(strlit "aw"))Ye87))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YOJ z _ acc m c Az Cz Vc)as ->.
rewrite YktM in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Yks8 account_rate u _ _ _(YlSW account_rate account_row_price YpV s u(strlit "i")(strlit "cap")YdC scan_fee m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(YzW account_rate _ _ _ _ YktL(Yfi _ _ _ _(account_row_work F)))(fun x r y w Rx Mx Hx E Nm W=>proj1(account_settled YpV s x y r w Rx Mx Hx E ltac:(destruct Nm as[->| ->];reflexivity)W))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(Yn _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Yb3)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(Ylwc u q None Mu A Eq I)as Aq.
refine(Qpb.YIf _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(Y7Z _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkZJ root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End Qdxv.

Module Qdxw.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QXQ QdeI QdeS Qdmr.
Definition counted_price m tail:N:=YI YpV+(YI Ye89+(YI YVw+(YI Ye87+
(1+((account_row_price+YI account_loop+(YI account_loop+scan_fee)*m)+tail))))).

Import Qa5i QGZ QGz QbK Qiw QFx QdLt QdpH Qdxv QjN QdYJ QdpC QWD.
Definition Ylwe:=6+Ylwd+YlGD.
Lemma Ylwf {F} root(start:state 64 F)C:
Yb7 C root start(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
apply YzW;[vm_compute;reflexivity|].
intros s r t k R M E Nt W;rewrite Ybb in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
Theorem Ylwg {F} root(start:state 64 F)C:
account_rate<=C ->
count_at_site root start YVw(strlit "aw") (YDJ 24) ->
YkZ9 root start 0 ->
(forall st,reached root start merge_program st ->YbL st merge_program YlGD) ->
(forall st,reached root start YhM st ->Y8 st) ->
Yb7 C root start YhM Ylwe.
Proof.
intros Big Ac Out Merge Arena s R M H.
pose proof(Arena _ R)as A.
unfold YhM,Yh in R|-*;cbn[guestFn_incorporate_tx_into_block body]in R|-*.
refine(Qpb.at_seq C _ _ _(1+(Ylwd+0)) (1+((1+(YlGD+0))+2))_ _).
- refine(Qpb.at_call C _ _ _ _ Ylwd 0 M H _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(YKt _ _ _ _ _ _ YpV M En ltac:(vm_compute;reflexivity))as Body;subst b.
refine(YME account_rate C(set_locals ls(dec_clock s))YpV Ylwd Big ltac:(vm_compute;reflexivity)M H _).
exact(builder_paid root start _ Ac Out(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run)M H A).
- intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Eu))as Ru.
pose proof(YQ _ _ _ _ Eu M)as Mu.
refine(Qpb.at_seq C _ _ _(1+(YlGD+0))2 _ _).
+refine(Qpb.at_call C _ _ _ _ YlGD 0 Mu Hu _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(YKt _ _ _ _ _ _ merge_program Mu En ltac:(vm_compute;reflexivity))as Body;subst b.
refine(Qpb.YIf C(set_locals ls(dec_clock u))merge_program YlGD _ Mu Hu _);[vm_compute;reflexivity|].
exact(Merge _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))Run)).
+intros t Et Ht.
exact(Ylwf root start C t(reached_child _ _ _ _ _ _ Ru(seq_right_run _ _ _ _ Et))(YQ _ _ _ _ Et Mu)Ht).
Qed.
End Qdxw.

Module Qdxx.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qfp QYl.
Section Rate.
Context {F:Type} (C:N).
Theorem Ylwh root(start:state 64 F)g body price d:
Yb7 C root start body price ->
Yb2 root start body price ->
@takes F body d ->0<d ->YI(While g body)+price<=C*d ->
Yb7 C root start(While g body) (YI(While g body)+price).
Proof.
intros Pay Flat Step Pos Fits s Re M H.
remember(room s)as n eqn:I;revert s I Re M H.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I Re M H r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaN YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[owed resumes]in X;
try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Step(dec_clock s)u _ M H B eq_refl)as[Adv Hu];
change(room(dec_clock s))with(room s)in Adv;
pose proof(Flat(dec_clock s)_ _ _(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M B nt J)as Pay0;
assert(smaller:room u<n)by lia;
destruct(YaN YI(While g body)u)as[h Hw];
destruct(IH _ smaller u eq_refl(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);
rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End Rate.
End Qdxx.

Module Qdxy.
Import Qbf Qaz Qai QZ.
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
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdPI QdPc QdPb Qa2 Qoo Qel Qci Qg6 QbOC Qdxw QjF Q21 Qrp QdRD QdpF QdpI Qc9 QGz Qat QdXU QYl Qfp Qdxx Qc1.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_rates:=[(strlit "create_ether",wd_credit_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=Ylwe+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\
wd_cost wd_rates Qc1.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.

Theorem wd_parts {F} root(start:state 64 F):
Yb2 root start credit_body wd_credit_price ->
Yb2 root start withdrawal_iteration wd_iter_rate/\
Yb2 root start Qc1.fresh_tx_call 3706.
Proof.
intros Credit.
assert(G:List.Forall(YbV root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor. }
destruct wd_rates_ok as(A&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|exact(wd_cost_sound _ _ _ _ _ G C)].
Qed.




Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+((YI(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)+wd_end_rate)))))).

Lemma Ylwi {F}:@takes F withdrawal_iteration 56.
Proof. exact(YlDg 40 withdrawal_iteration 56 ltac:(vm_compute;reflexivity)). Qed.
Theorem Ylwj {F} (s:state 64 F)C:
10000000000000<=C ->
Yb2 wb s(Yh guestFn_create_ether)wd_credit_price ->
Yb7 C wb s(Yh guestFn_incorporate_tx_into_block)Ylwe ->
Yb7 C wb s wb withdrawal_cost.
Proof.
intros Big Credit Inc.
destruct(wd_parts wb s Credit)as(Iter&FreshWork).
assert(Loop:Yb7 C wb s(While withdrawal_guard withdrawal_iteration)
(YI(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)).
{ refine(Ylwh C _ _ _ _ wd_iter_rate 56(YzW C _ _ _ _ _ Iter)Iter Ylwi _ _).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- refine(N.le_trans _ _ _ _(N.mul_le_mono_r _ _ 56 Big));vm_compute;discriminate. }
assert(Head:Yb7 C wb s Qc1.fresh_tx_call 3706)by(apply YzW;[vm_compute;reflexivity|exact FreshWork]).
assert(Tail:Yb7 C wb s wtail wd_end_rate).
{ unfold wtail;refine(paid_seq C _ _ _ _(1+(Ylwe+0))2 _(Ylwf _ _ C)).
refine(paid_call C _ _ _ _ _ Ylwe 0 _ _ _);[|reflexivity|intros;discriminate].
intros ps p sh Lookup;rewrite Ykwu in Lookup;injection Lookup as<- <- <-;exact Inc. }
unfold withdrawal_cost;unfold Yh;cbn[guestFn_process_withdrawals panLang.body].
apply paid_seq;[exact Head|].
apply paid_dec,paid_dec,paid_dec,paid_seq;[exact Loop|exact Tail].
Qed.
Eval vm_compute in withdrawal_cost.
End Qdxy.

Module Qdxz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdpD QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdpF QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao Qdxy Qfp Qld.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Import QdpQ QdR9 QdpR QdR8 Qdxw Qdxy.
Theorem Ylwk C:24500000000000<=C ->YFT C wb Qdxy.withdrawal_cost.
Proof.
intro Big.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)
(YaA _ _(YaA _ _(YkzX Yc3 YfK)(YkzY Yc3 YfK))
(YaA _ _(withdrawal_create_price Yc3 YfK)(withdrawal_merge_price Yc3 YfK))))).
intros input ctxt s0 k((D&Un) & (Counts&Accounts) &Price&Merge)sys Root Ms Heap.
unfold start_setup in D;pose proof(Yae _ _ _ D)as B.
unfold Yf2 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
assert(Budget:Yb7 C wb sys(Yh guestFn_incorporate_tx_into_block)Ylwe).
{ refine(Ylwg wb sys C Big(Accounts sys Root)Out(Merge sys Root)_).
intros x At;exact(YkZ5(set_clock k s0)x 0 M0 B U0 P0
(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)). }
exact(Ylwj sys C ltac:(lia) (Price sys Root)Budget sys(reached_root _ _)Ms Heap).
Qed.
End Facts.
End Qdxz.

Module Qdy0.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh Qdu8 QdNY.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition Ylwl:=strlit "process_withdrawals".
Definition item c a d w(p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else if bool_decide(f=Ylwl)then Some(YI p+(w+0))else ordinary c p
|_=>ordinary c p end.

Section Tail.
Variable last_price w:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
|O,_=>Some last_price
|Datatypes.S j,Seq(While _ _)q=>YjB 1(Yp7(Some b)(pool c a b d j q))
|Datatypes.S j,Seq l q=>YjB 1(Yp7(item c a d w l)(pool c a b d j q))
|Datatypes.S j,Dec _ _ _ q=>YjB(YI p)(pool c a b d j q)
|_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 QG.entry_call start YyY bloom_call_price.
Hypothesis Calls:YanT QG.entry_call start c.
Hypothesis Sys:Yb7 C QG.entry_call start YsD a.
Hypothesis Req:Yb7 C QG.entry_call start request_program d.
Hypothesis Wd:Yb7 C QG.entry_call start(Yh guestFn_process_withdrawals)w.
Hypothesis Tx:Yb7 C QG.entry_call start Yek b.
Definition enough p v:=forall n,v=Some n ->Yb7 C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YzW;[exact Fl|exact(Ylq6 start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d w p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R.
2:{ destruct(bool_decide(m=Ylwl))eqn:WdEq;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in WdEq;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi Ylwl=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Wd.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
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
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YsD,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->QdwB.finish_paid C QG.entry_call start p n.
Hypothesis Done:QdwB.finish_paid C QG.entry_call start Qdoo.YFZ last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(YjB 1(Yp7 x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(QdwB.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(QdwB.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yek q)(pool c a b d(Datatypes.S j) (Seq Yek q)).
Proof. intro Q;refine(seq_ok Yek q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qdoo.YFZ(pool c a b d O Qdoo.YFZ).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaV(pool c a b d 15%nat YaV).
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
End Qdy0.

Module Qdy1.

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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QduI Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE QdSF QdWu QdWw QdX1 QdX0 QLC QdX4 QdX5 Qgk QdOR QXQ QsZ QdX6 QdXG QdXH QBx Qdmg QdXK QY4 QdSM Q4f QdXN QdXO QBZ QCP QNI QdmG QduJ Qde7 QduK QduO QdeM QduP QduW Qduq Qdus Qdut Qdmh QdWg Qdmi Qduv Qduy Qdv1 Qdv3 Qdv4 Qdv6 Qdv8 Qdv9 QdvB QdXP Qdvw Qdvz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qvx Qdw0 Qdvy Qdu8 Qdu9 QduA Qdsc Qdw7 QdRT QdsZ QXQ Qb5 QdNY Qgk Qlh QeO Qfm QiJ Qwc QdwA Qdw8 Qfp.
Import Classical_Prop.
Import Qyz.


Lemma Ylwm:QdRk.covered_exit_facts_late 17.
Proof.
refine(YbZ _ _ _(Qdw7.covered_exit_facts_hold Yc3 YfK)).
intros input ctxt s0 k E T b last At Visit Time.
destruct(E T b last At Visit Time)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&A&B&C&D&G&F&H&I&J&Small&R).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj A(conj B(conj C(conj D(conj G(conj F(conj H(conj I(conj J R))))))))).
Qed.

Definition fixed:N:=Qdwn.YlvE.
Definition last p:=QdwZ.allowance fixed(Y0B p).
Import Qdwt Qdww.


Definition Ylwn:=match YaV with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition remainder:=match YaV with Seq _ q=>q|_=>panLang.Skip end.
Lemma Ylwo:YaV=Seq(panLang.Call(Some(None,None)) (strlit "process_unchecked_system_transaction")Ylwn)remainder.
Proof. reflexivity. Qed.
Import Qdx2 Qdxu.

Definition Ylwp(p:prices)cap n:=covered_starts(fun _ _ s0 k=>
(cap=234880305 \/limited(set_clock k s0)cap) ->
YanT QG.entry_call(set_clock k s0)(Y0B p) ->
Yb2 QG.entry_call(set_clock k s0)YiK n).
Theorem Ylwq(Ready:QdpB.YlkI) (p:prices)cap rate a b d k spent total:
(forall cost,region_quote QdwY.YlvD silent(QdwM.known_env cost)Qdoo.YFZ=Some(open_value cost(fixed,QdwZ.final_sites))) ->
24500000000000<=rate ->YFT rate YsD a ->YFT rate Yek b ->
YFT rate request_program d ->
Qdy0.pool(last p)Qdxy.withdrawal_cost(Y0B p)a b d 15%nat YaV=Some k ->
k+rate*cap<=spent ->
1000<=spent ->
region_quote(from_beacon spent)silent block_known YiK=Some total ->
Ylwp p cap total.
Proof.
intros Final Big S T Req Price SmallCap Gap Head.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _ Yc3(Qdxz.Ylwk Yc3 YfK rate ltac:(lia))))
(YaA _ _(Qdwm.covered_bloom_call_late 17 ltac:(lia) (Qdw7.covered_exit_facts_hold Yc3 YfK)) (YaA _ _(YaA _ _(Qdwe.YlvR 17 ltac:(lia)Ylwm)S) (YaA _ _ T(YaA _ _ Req(YaA _ _ QdwF.YluZ(YaA _ _ Qdoe.sharp_set(YaA _ _ Qdoe.sharp_root(QdpB.state_root_low Ready)))))))))).
intros input ctxt s0 r((D&Facts&Wd) &CheapBloom& (Hash&System) &Rows&Request&TailPrices&SetCost&RootCost&Z)Limit Calls.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
assert(Bloom:Yb2 QG.entry_call(set_clock r s0)YyY bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);vm_compute;discriminate. }
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock r s0)M B(YgY _(proj1 M)Sites))as(U&P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(YluP(set_clock r s0)u M B U P At)as(H&Cap).
rename Rows into Loop.
pose proof(QdwZ.YlvI fixed Final(set_clock r s0) (Y0B p)M Hash CheapBloom Calls SetCost RootCost(fun s=>Qdws.YlvZ input ctxt s0 r s D Sites)TailPrices Z rate ltac:(lia))as Done.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)YsD sys))as[(sys&Reach)|Absent].
2:{ rewrite Ylwo in At,E,W.
pose proof(Qdwx.Ylvb _ _ _ _ _ _ _ _ QdMX.YkfF Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ Gap));vm_compute;discriminate. }
assert(Reduced:room u<=cap).
{ destruct Limit as[->|Limit];[|exact(Limit u At)].
destruct(Qdwt.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp&Ph&Low&High)&Size).
rewrite(YDg u hp Ph High);change(w2n Yz)with 2952790016;lia. }
pose proof(Qdy0.pool_ok(last p)Qdxy.withdrawal_cost(set_clock r s0) (Y0B p)rate a b d M Bloom Calls System Request Wd Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _(N.le_trans _ _ _ X(proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Reduced)))SmallCap).
Qed.
Lemma Ylwr p cap n:Ylwp p cap n ->Ylwb p cap n.
Proof. intro H;refine(YbZ _ _ _ H);intros i c s k J L;exact(J(or_intror L)). Qed.
Lemma Ylws p n:Ylwp p 234880305 n ->Ylq8 p n.
Proof. intro H;refine(YbZ _ _ _ H);intros i c s k J;exact(J(or_introl eq_refl)). Qed.
End Qdy1.

Module Qdy2.
 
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
Import QaA QbA Qb2 QbJ QcX Qdt Qka QyI QY QT Qah QU Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QZ QcH QdU QcY Qdx QcG QaM QhZ Qds Qcb QaH QaN QQ Qaw Q4L Qbb Qeq Qab QaD QdA QvE Qn1 Qa0 QbL QJ QbQ Qgb Qa7 Qaa QN Qdd Qfj Qaq Qas QcU Qad Qa5 Qdz Qam QiK Qay QqZ Qb1m QE5 QiS Qamn Qae.
Open Scope N_scope.
Import alignment.
Import Qjd.
Local Opaque Yi guestAst evaluate.
Local Abbreviation lo:=(n2w 88:word 64).

Lemma Ylwt {F}(s6 s7:state 64 F)mv tx ev n:
Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->Ya s6(strlit "tx")tx ->
w2n tx+208<=w2n mv ->w2n mv+176<dimword 64 ->Yj s6 tx 200=panSem.Word n ->
evaluate(Yeky,s6)=(None,s7) ->Yj s7 mv 96=panSem.Word n.
Proof.
intros Lm Le Lt Below Fit Cell Run;rewrite call_branch_shape in Run.
change(m_chain Yel3)with(Seq(Y3f 32(YKm 152))(Seq(Y3f 88(YKm 192))(Seq(Y3f 96(YKm 200))(m_chain(List.skipn 3 Yel3)))))in Run.
destruct(Ya4 _ _ _ _ Run)as(x1&R1&T1);destruct(Ya4 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya4 _ _ _ _ T2)as(x3&R3&T3).
assert(Lw:forall k(s:state 64 F)v,eval s(YKm k)=Some v ->exists w,v=ValWord w)by(intros k s v E;exact(Yg0 s _ v E)).
destruct(Y7B s6 x1 32 _ mv R1 Lm(fun v E=>Lw 152 _ v E))as(w1&_&K1&_&_&L1&_).
destruct(Y7B x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lm) (fun v E=>Lw 192 _ v E))as(w2&_&K2&_&_&L2&_).
destruct(Y7B x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lm) (fun v E=>Lw 200 _ v E))as(w3&E3&_&P3&_&L3&_).
assert(Lx:locals x3=locals s6)by congruence.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yel3) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Yel3 List.skipn List.In]in In;unfold Ya in Le.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;
first[exact(Yg0 s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Lx,Le in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yel5 _ x3 s7 mv T3 ltac:(rewrite Lx;exact Lm)Wd)as(K&_).
unfold Yj in*;rewrite K,P3.
2:{ intros o e In E;cbn[Yel3 List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;
apply(f_equal(@w2n 64))in E;rewrite !Yxl in E by lia;lia. }
assert(T:Ya x2(strlit "tx")tx)by(unfold Ya;rewrite L2,L1;exact Lt).
pose proof(Ymk x2 _ _ _(Ybd x2(strlit "tx")tx(n2w 200)T)E3)as Q.
assert(Far:forall o,o<=88 ->(tx+n2w 200)%w<>(mv+n2w o)%w)
by(intros o O E;apply(f_equal(@w2n 64))in E;rewrite !Yxl in E by lia;lia).
rewrite K2,K1 in Q by(apply Far;lia);rewrite Cell in Q;symmetry;exact Q.
Qed.

Lemma Ylwu {F}(s6 s7:state 64 F)mv ev:
code s6=Yi ->Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->w2n mv+176<dimword 64 ->
evaluate(YOd,s6)=(None,s7) ->Yj s7 mv 96=panSem.Word(n2w 0).
Proof.
intros C Lm Le Fit Run;rewrite creation_branch_shape in Run.
destruct(YelA _ _ _ _ _ s6 s7 Run)as(b1&ls1&rt1&v1&u1&last&En1&Ev1&Inner& ->).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in*.
destruct(YelA _ _ _ _ _ en last Inner)as(b2&ls2&rt2&v2&u2&last2&En2&Ev2&Tail& ->).
assert(Cen:code en=Yi)by(unfold en;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Ev1);exact C).
destruct(Y8U en u2 _ b2 ls2 rt2 v2 Cen En2 Ev2)as(p&nb&_&_& -> &_).
set(en2:=set_var(strlit "ct")(ValWord p)(set_locals(locals en)u2))in*.
destruct(Ya4 _ _ _ _ Tail)as(y1&Ec&Es).
destruct(YbC _ _ _ _ _ Ec Logic.I)as(vs3&b3&ls3&rt3&v3&z3&_&_&_&_&Ey1).
assert(Lct:Ya y1(strlit "ct")p)
by(subst y1;unfold Ya,en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lmy:Ya y1(strlit "m")mv)
by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite Ygt by discriminate;unfold en;cbn[set_locals locals];rewrite Ygt by discriminate;exact Lm).
assert(Ley:Ya y1(strlit "empty")ev)
by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite Ygt by discriminate;unfold en;cbn[set_locals locals];rewrite Ygt by discriminate;exact Le).
clearbody en en2;clear Ey1 Tail Ec.
change(Yj last2 mv 96=panSem.Word(n2w 0)).
change(m_chain Yel4)with(Seq(Y3f 32(Var Local(strlit "ct")))(Seq(Y3f 88(Var Local(strlit "empty")))(Seq(Y3f 96(panLang.Const(n2w 0)))(m_chain(List.skipn 3 Yel4)))))in Es.
destruct(Ya4 _ _ _ _ Es)as(x1&R1&T1);destruct(Ya4 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya4 _ _ _ _ T2)as(x3&R3&T3).
unfold Ya in Lct,Ley,Lmy.
destruct(Y7B y1 x1 32 _ mv R1 Lmy ltac:(intros v E;cbn[eval]in E;rewrite Lct in E;injection E as<-;eauto))as(w1&_&_&_&_&L1&_).
destruct(Y7B x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;rewrite L1,Ley in E;injection E as<-;eauto))as(w2&_&_&_&_&L2&_).
destruct(Y7B x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w3&E3&_&P3&_&L3&_).
cbn[eval]in E3;injection E3 as<-.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yel4) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v _ Ev;cbn[Yel4 List.skipn List.In]in In.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(Yg0 s _ v Ev)|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yel5 _ x3 last2 mv T3 ltac:(rewrite L3,L2,L1;exact Lmy)Wd)as(K&_).
unfold Yj;rewrite K,P3;[reflexivity|].
intros o e In E;cbn[Yel4 List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;
apply(f_equal(@w2n 64))in E;rewrite !Yxl in E by lia;lia.
Qed.
Definition Ylwv {F}(s:state 64 F)mv(dlen:word 64):=Yj s mv 96=panSem.Word(n2w 0) \/Yj s mv 96=panSem.Word dlen.

Theorem Ylww {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:
Yo m h0 ->w2n h0<=w2n Yz ->YkF bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->
w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->
YAr s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->
eval u(YKm 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) ->
(forall u,reached YMh s5 YOd u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelC m h0 bo arr pl rows n bs cells u(clock site)) ->
(exists st pad,Yb4 s5 st pad YG) ->
forall tx dlen,Ya s5(strlit "tx")tx ->w2n tx+208<=w2n mv ->Yj s5 tx 200=panSem.Word dlen ->
caller_path Ym0 YcS site YMh s5 ->Ya site(strlit "m")mv/\Ylwv site mv dlen.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)tx dlen Tx5 TxLow Len5 R.
pose proof(Yekk m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(Y8U s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yab hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yo s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)
by(intros y Ny;unfold s6;rewrite Ygt by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YDB bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YHL;apply(Yefw bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yel2 k In)). }
assert(Ti6:YAr s6(n2w 88)tab 20 24 tab_ak).
{ apply(Yel8 s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yo in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(Ylo _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))
by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YKm 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb4 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
 
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))
by exact(YelF s6(YKm 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Cell7:Ylwv s7 mv dlen).
{ destruct(bool_decide(r=n2w 0));cbn[negb]in E7.
- change(evaluate(YOd,s6)=(None,s7))in E7.
left;exact(Ylwu s6 s7 mv hp5(proj1 M6)Lm6 Le6 ltac:(pose proof(w2n_lt tab);lia)E7).
- change(evaluate(Yeky,s6)=(None,s7))in E7;right.
refine(Ylwt s6 s7 mv tx hp5 dlen Lm6 Le6 _ TxLow ltac:(pose proof(w2n_lt tab);lia)_ E7).
+unfold Ya;rewrite Lc6 by discriminate;exact Tx5.
+unfold Yj;rewrite Mem6;exact Len5. }
assert(Post:(r=n2w 0 ->Yj s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj s7 mv field=Yj s6 mv field) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\
FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\
FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
exists H7 kv,Yo s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yz/\
memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\
(r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YOd,s6)=(None,s7))in E7.
assert(A6:reached YMh s5 Yekw s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YMh s5 Yekx s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YMh s5 YOd s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YelE m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh
Hs6 ltac:(exact(Ylo _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yeky,s6)=(None,s7))in E7.
destruct(Yel9 m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)
as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yo;rewrite G7;exact Hs6|split;[exact(Ylo _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YAr s7(n2w 88)tab 20 24 tab_ak).
{ apply(Yel8 s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yo in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
 
destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Y7B s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))
as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)
by(intros c Oc E;subst c;rewrite Yxl in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YDB bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YHL;apply(Yefx bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YAr s8(n2w 88)tab 20 24 tab_ak).
{ apply(Yel8 s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yo in*;rewrite G8;exact Hs'|unfold Yo in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yxl by lia;lia]).
assert(Hh8:Yo s8 H7)by(unfold Yo;rewrite G8;exact Hh7).
 
destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yo in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(Yha s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yel1 s8 _(mv+n2w 32)%w kv);[exact(Ybd s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yo s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yz/\YYq s8 hp tab 20 24 a/\
forall b len,owns b len ->YnB b len tab(array_keys a)(array_nodes a)(array_order a)(YcZ a)24/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YnB,YU.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;
pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,Ycy kv 20 c ->exists b len,owns b len/\YB b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(YXV(n2w 88)tab kv 20 Yekn At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(YXV tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yz)with 2952790016 in Hi7;
destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(Yeku s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)
as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yo in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
pose proof(YQ _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YDB bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q;rewrite Hh8 in Q;injection Q as<-.
apply YHL;apply(Yegn m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YB;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Yefv bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
 
destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Y7B s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9
ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YDB bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YHL;apply(Yefx bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yxl in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Y7B s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)
ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YDB bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YHL;apply(Yefx bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yxl in A by lia;lia. }
pose proof(YelG _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
split;[unfold Ya;rewrite L11,L10,L9,L8;exact Lm7|].
unfold Ylwv,Yj in*;assert(Off:w2n(mv+n2w 96)%w=w2n mv+96)by(apply Yxl;pose proof(w2n_lt tab);lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxl in E by(pose proof(w2n_lt tab);lia);lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 96)%w(or_introl(conj eq_refl eq_refl)))by
(unfold YB;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);exact Cell7.
Qed.

Theorem Ylwx {F}(a:state 64 F)mv bo arr pl rows n bs cells site:
mapped a ->Yo a mv ->w2n mv<=w2n Yz ->YkF bo arr pl rows n bs cells a ->(exists c,cells c) ->
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) ->
(exists st pad,Yb4 a st pad YG) ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) ->
(exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) ->
(forall sn s1 tab,reached Yjz a Yto sn ->child_run Yto sn YKq s1 ->Yo sn tab ->
(exists base,FLOOKUP(globals s1)YDa=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YB lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YKm 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) ->
(forall u,reached Yjz a YOd u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YelC a mv bo arr pl rows n bs cells u(clock site)) ->
forall tx dlen,Ya a(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+208<=w2n mv ->Yj a tx 200=panSem.Word dlen ->
caller_path Ym0 YcS site Yjz a ->Ya site(strlit "m")mv/\Ylwv site mv dlen.
Proof.
intros Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA tx dlen Txa TxLo TxHi Len R.
pose proof(Yekk a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YHL;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached Yjz a(DecCall(strlit "m")One(strlit "msg_new")[]YZv)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached Yjz a YZv(set_var(strlit "m")v(set_locals(locals a)mid)))
by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yefc(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Yefy a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YQ _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yab mv(n2w 176))).
{ pose proof(YelJ mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yz)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yab mv(n2w 176))in*.
pose proof(YDB bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YHL;apply(Yefw bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))
by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(YelL YelK Yto Yjz a sm site mv Path Qm Msm Lmm
ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;
change(w2n Yz)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))
as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YDB bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YHL;apply(Yefx bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yo sn tab)by(unfold Yo;rewrite Gsn;exact Hmid).
pose proof(YDB bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yo in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(YelM a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn
ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(Ylo _ _))
ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)
Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yo in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite Ygt by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)
by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached Yjz a YKq s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(Yeko a mv bo arr pl rows n bs cells s1 tab stop site Yjz a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(Ylo _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(Yekt a mv bo arr pl rows n bs cells s3 tab site Yjz a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
change(w2n YG)with 2701132496 in TxLo,G80.
assert(Off:w2n(tx+n2w 200)%w=w2n tx+200)by(apply Yxl;pose proof(w2n_lt mv);lia).
refine(Ylww a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ylo _ _)Atk Ti5 Gk Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab _ _ _ tx dlen _ TxHi _ R5).
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YB;change(w2n lo)with 88;lia.
+intros u AtU Mem Send;apply(GA u(Yn _ _ _ _ _ _ Q5 AtU)).
*rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
*intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2).
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yak _ _ Cs Yjz a YMh s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yak _ _ Cp Yjz a YMh s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
+unfold Ya;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;rewrite La_s1 by discriminate;exact Txa.
+unfold Yj in*;rewrite(Mc5(tx+n2w 200)%w ltac:(lia)ltac:(lia)),(Mc3(tx+n2w 200)%w ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1(tx+n2w 200)%w ltac:(lia)),(Ksn(tx+n2w 200)%w ltac:(lia));exact(eq_trans(Low(tx+n2w 200)%w ltac:(lia))Len).
Qed.
End Qdy2.

Module Qdy3.
 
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
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi Q2N QddJ Q6s Q71 QY QmJ Qa7i Q8K.

Import QddK QNy.

Import QFJ Qax Qkd Qbl Qa7d Qjd.
Local Definition Ylwy(p:prog 64):=match p with Dec x _ _ _=>bool_decide(x=Q2N.access_key)|_=>false end.
Local Definition any_call(f:funname):=existsb(fun g=>bool_decide(f=strlit g))["count_tokens_in_data";"u256_is_zero";"memeq"].
Local Definition Ylwz:prog 64:=match Y5p with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Local Definition Ylx0:exp 64:=match Y5p with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Local Example body_shape:Y5p=Dec(strlit "data")One Ylx0(Dec nkey One(YvX 200)Ylwz).
Proof. vm_compute;reflexivity. Qed.
Local Example tail_marked:Ylwy Yb9s=true/\Ylwy Y5p=false/\
Ylwy(Dec nkey One(YvX 200)Ylwz)=false/\local_path_check nkey any_call Ylwz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example fees_closed:forallb(YaG Ylwy any_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ylwz Yb9s Y5p Ylx0.
Lemma Ylx1 {F}(s a:state 64 F)tx n:code s=Yi ->Ya s(strlit "tx")tx ->
reached Y5p s Yb9s a ->Ya a nkey n ->Yj s tx 200=panSem.Word n.
Proof.
intros C Tx R Nn;destruct tail_marked as(Mt&Mb&Mn&Check).
destruct(Ya2 _ _ _ _ R)as[(E&_)|(q&u&Edge&Rest)];[rewrite E in Mb;congruence|].
rewrite body_shape in Edge;inversion Edge;subst.
destruct(Ya2 _ _ _ _ Rest)as[(E&_)|(q&w&Edge2&Rest2)];[rewrite E in Mn;congruence|].
inversion Edge2;subst.
pose proof(YbkG Ylwy any_call nkey Ylwz(set_var nkey val0(set_var(strlit "data")val s))fees_closed C Check _ _ Rest2 Mt)as Same.
lazymatch goal with H:eval _(YvX 200)=Some _|- _=>rename H into Ev2 end.
unfold Ya in Nn;rewrite Same in Nn;cbn[set_var set_locals locals]in Nn;rewrite FLOOKUP_UPDATE in Nn.
destruct(decide _)as[_|Bad]in Nn;[|contradiction Bad;reflexivity];injection Nn as ->.
rewrite(Yb9d _ s)in Ev2;[exact(YbCa s tx 200 n Tx Ev2)| |reflexivity|reflexivity].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Transparent Ylwz Yb9s Y5p Ylx0.
Theorem Ylx2 {F} (s t:state 64 F)ret:
forall tx,Ya s(strlit "tx")tx ->mapped s ->evaluate(Y5p,s)=(Some(panSem.Return ret),t) ->
exists ws n r v,Yj s tx 200=panSem.Word n/\YbAL s ws/\ (eval s(YvX 0)=Some(ValWord(n2w 0)) ->ws=[]) /\ w2n n<=Yjo 1/\r<=12000/\
ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+Y9I ws)*16+(12000+r)))].
Proof.
intros tx Tx M E;destruct(YbAo _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(YgF _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ma':mapped a)by(split;[rewrite(Yll _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
destruct(YbAO a z ret Ma' Seg)as(ws&q&fin&Receipt&Qpath&_&_&_&Tok).
pose proof(YbAP _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YbAL a widths/\ (eval a(YvX 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge Y8u(n2w(Y9I widths))).
{ destruct(classical_dec(eval a(YvX 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(YlRH a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws&Receipt&Chose&Tok).
destruct(YaD Yb9Y Yb9a charge last ret eq_refl Work)as(mid&B&Tail).
destruct Prices as(Nn&_&Rec&_&Size&_&Cap&_).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaP.Ybk nkey Yb9Y eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaP.Ybk recipient Yb9Y eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid Y8u(n2w(Y9I ws)))by(unfold Ya;rewrite(QaP.Ybk Y8u Yb9Y eq_refl _ _ _ B Logic.I);exact Tok).
destruct(YlRG mid _ ret n r ws Nmid Rmid Tmid Tail)as(v&Value).

assert(Fa:forall off,eval a(YvX off)=eval s(YvX off))by(apply Yb9d;[exact TxA|exact Ma|exact(YbD _ _ _ _ R)]).
exists ws,n,(w2n r),v;split;[exact(Ylx1 s a tx n(proj1 M)Tx R Nn)|].
split;[|split;[rewrite<-(Fa 0);exact Chose|auto]].
unfold YbAL in*;destruct Receipt as[(-> &Tag)|(p&k&Addr&Nrows&Rows)].
- left;rewrite<-Fa;auto.
- right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows.
Qed.
Definition Ylx3 {F}(s:state 64 F)tx:=exists p count widths,
Yj s tx 208=panSem.Word p/\Yj s tx 216=panSem.Word count/\list.LENGTH widths=w2n count/\slots widths<=92274688/\
stored_widths(memory s)p 0 widths.
Definition Ylx4 {F}(s:state 64 F)tx:=exists n,Yj s tx 200=panSem.Word n/\w2n n<=262144.
Theorem Ylx5 {F} (s t:state 64 F)tx ret:
Ya s(strlit "tx")tx ->mapped s ->evaluate(Yand,s)=(Some(panSem.Return ret),t) ->
Ylx3 s tx ->Ylx4 s tx.
Proof.
intros Tx M Run Listed;pose proof(proj1 M)as C.
destruct(YaMq _ _ _ C Run)as(gas&reg&fl&_&Val&_&_&Limit).
destruct(Yyr _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&val&z&endst&Args&L&R&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(Y5p,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Yb9c s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(Ylx2 child z val tx Local M Calc)as(ws&n&r&v&Cell&Receipt&Legacy&Data&Rec& ->).
exists n;split;[exact Cell|].
pose proof(YbAS _ _ Receipt)as Rows.
assert(Keys:slots ws<=92274688).
{ destruct Receipt as[(-> &_)|(q&m&Q&NumM&Cells)];[vm_compute;discriminate|].
destruct Listed as(p&count&widths&Base&Num&Len&Keys&Stored).
pose proof(YbCa _ _ _ _ Local Q)as Bq.
pose proof(YbCa _ _ _ _ Local NumM)as Bm.
change(Yj s tx 208=panSem.Word q)in Bq;change(Yj s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
assert(Same:widths=ws)by(eapply YbBt;[exact Cells|exact Stored|exact Len|intros;reflexivity]).
subst ws;exact Keys. }
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u&last&_&Slots&End).
apply YtR in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as<-;unfold YaMp in Val;injection Val as _<-.
change(Yjo 1)with 31104957929 in Data;change(Yjo 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec.
change(w2n(n2w((4*w2n n+Y9I ws)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold Y9I in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
Import QG QJ QQ Qn1 QN QT Qab Qaa Qaj Qau QU Q26 Qam Qu2 Q33 Q7q QRY Qch Q7d Qbr QNy QaN Q28 QB4 Qka QSr QaM Qai Qae Qad Q4V Qaw Qag QdJ Qan Qaf ProtectedGlobal Qah QddM QddN QZ QaXN Q71.
Local Abbreviation price:= (Yfe "price").
Local Abbreviation charge:=(Yfe "intrinsic").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Theorem Ylx6 {F}(start m p:state 64 F)tx:
mapped start ->reached QG.entry_call start(Yde false)m ->
caller_path price YfP p(Yde false)m ->
Ya p(strlit "tx")tx ->Ylx3 p tx ->Ylx4 p tx.
Proof.
intros M R Path Name Listed.
destruct YlRM as(First&Slots&Read).
destruct(Ywy charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yxv _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfH _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact Yadx).
pose proof(Yf5 _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Ylx3,Ylx4,Yj in*;rewrite Mem in*.
assert(No:price YaeM=false)by reflexivity.
unfold YaeM in No,Tail.
destruct(YO7 _ _ _ _ _ _ _ _ _ No Tail)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some
([(tx_key,One);(YZ5,One)],(Yand,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)D L)as ->.
pose proof(Yb9c s _ _ _ _ _ _ _ Args D(proj1 Ms)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
exact(Ylx5 child z tx v Local Ms Calc Listed).
Qed.
Lemma Ylx7 {F}(p en:state 64 F)tx hp:
Y9J en tx ->Yo en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
Ylx3 p tx/\(forall i,i<=216 ->Yj p tx i=Yj en tx i).
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yj p tx i=Yj en tx i).
{ intros i B;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|exact Header].
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact K|]]]].
apply(YbCC(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qdy3.

Module Qdy4.
 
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
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Example environment_path_slots:
first_before(Yfe "price")YeB(Yde false)=Some YfP/\
spine_slot YeB(strlit "tx")(Yde false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Import QddM QddN QcFH Qdy3 QaXN.
Lemma Ylx8 {F}(s:state 64 F)tx hp:Y9J s tx ->Yo s hp ->w2n tx+208<=w2n hp.
Proof.
intros(a&n&widths&_&_&_&_&_& (h&fp&sp&Ph&_&Above&_) &_)H.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as<-;lia.
Qed.
Theorem Ylx9 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
exists decoded ts,Ya en(strlit "tx")decoded/\Yo en ts/\w2n decoded+208<=w2n ts/\Y9J en decoded/\Ylx4 en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Ywy(Yfe "price")YeB _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhoZ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
exists decoded,hp;split;[exact Named|split;[exact(proj1 Ap)|]].
destruct(YhnM start en lower decoded M At Te Input Named)as(_&Pre&_);split;[exact(Ylx8 _ _ _ Pre(proj1 Ap))|split;[exact Pre|]].
assert(TpName:Ya p(strlit "tx")decoded).
{ destruct(YbC _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_&Em).
unfold Ya;rewrite(Yxv _ _ _ _ _(strlit "tx")Head eq_refl),Em;exact Named. }
destruct(Ylx7 p en decoded hp Pre(proj1 Ap))as(Listed&Header).
{ intros a Lo Hi;apply PriceWords;[change(2701132496<=w2n bs)in Sponge;lia|right;lia|exact Hi]. }
destruct(Ylx6 start m p decoded M Rm Head TpName Listed)as(n1&Cell&Small).
exists n1;split;[rewrite<-Header by lia;exact Cell|exact Small].
Qed.
End Qdy4.

Module Qdy5.
 
Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qcc Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcrZ QiE QmF QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcrZ QiE QiK Qcc Qcr.
Import words.
Import asm.
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc Qcra QcEs Q9A QpR QcEV QmF.

Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcrZ QiE QiK Qcc Qcr.
Import words.
Import asm.
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo QaZ Qav QkH QPk Qwl QaY Qbx Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM QMx Qxr QiK QUV Qcra QcEs Q9A Qb2d QbX7 QcEF QcEt QcE8 QcFN QcDz QaT Qax Qkd Qbk QcFP QcF5 QcFa QcFc QcFZ QcFb QcFS QbX5 Qox QoO Qjd Qaw1 QgE QXf QPn QQK Qcj Q46 QcFK QcFJ Qlz QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF3.

Import QcFL Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU.



Import QcFR QpR QcF6 QcFI QPB QLK QmP Qb0 QbX0 QcFO QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QHa QcFo QcFq QcEQ QoG QSE QRk QcER QcFv QcFe QSz QcFd Qcrb QcFx QmF.

Import Qb1y Qb2G Qb2s Qb2I Qb27 Q3S QcFQ QRY Qdy2.

Open Scope N_scope.
Local Opaque guestAst Yi.

 
Definition YlxA {F}(e:state 64 F):=exists tx ts n,Ya e(strlit "tx")tx/\Yo e ts/\
w2n YG<=w2n tx/\w2n tx+208<=w2n ts/\Yj e tx 200=panSem.Word n/\w2n n<=262144.
 
Definition YlxB {F}(s:state 64 F):=exists msg,Ya s(strlit "m")msg/\
exists n,Yj s msg 96=panSem.Word n/\w2n n<=262144.
Theorem YaWd input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
forall pre m site,reached QG.entry_call start Yal pre ->inv pre ->
Yj pre bo 24=Yj first bo 24/\YoV pre bs bo arr ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
caller_path Ym0 YcS site(Yde false)m ->
lower<=clock site ->
inv m ->YeaP bo arr pl rows n bs cells m ->
(forall e,caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->YlxA e) ->
YlxB site.
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YC0 input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yqe input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables Data.
assert(Mid:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekQ start pre m lower bs pl rows n bo arr c M(Yae _ _ _ D)U P
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yo e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->caller_path Ylc Yjz a Yd9 e ->Yo a mv ->
(forall h,Yo e h ->w2n h<=w2n mv) ->reached Yjz a YOd u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,Ya u(strlit "sender")key/\forall protect,Yem6 u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhmP input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yena start e a u bs pl rows n bo arr tx log buf key mv _ M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YenL u tx key _ Hit)]. }
assert(InvE:forall e,caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhmO input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
destruct(Ywy Ylc Ym0 _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(Ywy YeB Ylc _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(YaE _ _ _ _ Ras)as Ta;pose proof(YaE _ _ _ _ Rea)as Te.
pose proof(InvE e ToE ltac:(lia))as Ie.
assert(Fl:Yelo e bs(w2n YG)).
{ pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhlj e bs pl rows n bo arr c Cat row tab Member RowSlot);lia. }
assert(Bs:w2n bs<=w2n bo)by lia.
pose proof(Yae _ _ _ D)as B.
pose proof(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(Yelu start e a bo arr pl rows n bs cells M B Cells AtE EtoA Sponge Bs Fl Ie)
as(mv&Ha&Limit&Ia&Sp&Lay&OrdA).
pose proof(Yn _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeaH start m lower M B U P Mid ltac:(pose proof(YaE _ _ _ _ Rma);lia))
as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm pre m e a mv At Initial Fresh ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit)as(((nk&Nk&Bound) &RowsA) &Recipient).
assert(NkVal:w2n(n2w nk:word 64)=nk)by(rewrite w2n_n2w;apply N.mod_small;change(nk<18446744073709551616);lia).
destruct(YelX m a h mv(n2w nk)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)
Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(Ybx7 start e Yd9 M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
destruct(Data e ToE ltac:(lia))as(tx&ts&dlen&NameE&Hts&FloorTx&RoomTx&Cell&Small).
unfold Yo in Hts,He;rewrite He in Hts;injection Hts as<-.
pose proof(OrdA eh He)as Oh.
assert(TxA:Ya a(strlit "tx")tx)by(unfold Ya;rewrite(Yxv _ _ _ _ _(strlit "tx")EtoA eq_refl);exact NameE).
assert(CellA:Yj a tx 200=panSem.Word dlen).
{ unfold Yj in*;rewrite(Yeme e a eh _ _(tx+n2w 200)%w Me He Le
(Yelt start e M B AtE)EtoA);[exact Cell| |];
rewrite Yq by(pose proof(w2n_lt eh);lia);lia. }
destruct(Ylwx a mv bo arr pl rows n bs cells site Ma Ha Limit Ia Cells Sp ltac:(exists Yc8,Yc7;exact Lay)KS KK)
with(tx:=tx)(dlen:=dlen)as(Named&Short).
- intros sn s1 tab Q Cr Hp.
destruct(YemY start sn s1 tab M B(Yn _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))
as(base&Pb&L0&R0).
split;[exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L0;lia|exact R0]]|].
split;[exact(RowsA sn s1 tab Q Cr Hp)|].
exact(YeoD start e a sn s1 mv tab M B AtE EtoA Ha Limit OrdA Recipient Q Cr Hp).
- intros u R Send MemKeep.
destruct(Hits e a u mv ToE ltac:(lia)EtoA Ha OrdA R Send MemKeep)as(key&Name1&Pair).
exact(YemC a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name1(Pair _)).
- exact TxA.
- exact FloorTx.
- lia.
- exact CellA.
- exact After.
- exists mv;split;[exact Named|destruct Short as[Z|Z]].
+exists(n2w 0);split;[exact Z|change(0<=262144);lia].
+exists dlen;split;[exact Z|exact Small].
Qed.

Theorem YlxC input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->
forall entered fresh,reached QG.entry_call start Yal entered ->
evaluate(Qc1.fresh_tx_call,entered)=(None,fresh) ->
caller_path Ym0 YcS sc(Yde false)fresh ->YlxB sc.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
intros en mid Ren Fresh Path.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexf start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUO start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
apply(YaWd input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables).
intros e PathE TimeE.
assert(Body1:forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v)
by(intros u v r Ru Ev Tv Gu;exact(Body u v r Ru Ev ltac:(lia)Gu)).
assert(Inp:forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(proj1(Spans iter T R))).
destruct(Qdy4.Ylx9 input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(tx&hp&Nm&Hen&Room&_& (dlen&Cell&Small)).
destruct(QduU.YlqP input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(_&_&_&_&tx1&hp1&Nm1&NmE&Hen1&Ts&Keep& ((LocE&_) &_) &Lo&_).
unfold Ya in Nm,Nm1;rewrite Nm in Nm1;injection Nm1 as<-.
unfold Yo in Hen,Hen1;rewrite Hen in Hen1;injection Hen1 as<-.
assert(Rm:reached QG.entry_call start(Yde false)mid)
by(eapply reached_child;[exact Ren|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ PathE))as AtE.
destruct(Yhou input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init Body1 Spans Mf Seed Low Sponge BsBo BoArr Code en mid e Ren Fresh PathE TimeE)
as(_& (tx2&r2&eh&Nm2&_&_&He&Hr&_) &_).
unfold Ya in NmE,Nm2;rewrite NmE in Nm2;injection Nm2 as<-.
exists tx,eh,dlen;split;[exact NmE|split;[exact He|split;[exact Lo|split;[exact(Qdy4.Ylx8 _ _ _ LocE He)|split;[|exact Small]]]]].
unfold Yj in*;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qdy5.

Module Qdy6.
 
Import Qc2u.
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
Import QT Qah QU Qcc Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiK.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac Qcy Qam Qab QaM QU Qew QdK Qan Qaz Qby Qer QeC QaB QkN Qcn Qwo QbPv Qxl QvQ QwL Qis QjC QjJ Qnh QjS QeA Qb5 Qb0 Qdw Qa9 Qca Qaq Qdq Qev QfA Qjj QbRP QbRO QtI Qcc QwO QfP Q0n QcDy QZr QiK QpN QWP Q9A QpR QPB QIb QcFo QSE Qlr QqU QRd QcFy QcFz Qv9 QIW Qug QFP QcH6 Q4B QcH7 QbWY QIZ QcHC QLW QTl QcHE QcHF QcHG QcHH Qc2t QNh QcHI QcC1 QbXE QcBo QaC Qa7 QHa QcHJ QlU QCA Qd0 QY.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Import QaN Qn1 Qdy5.
Theorem YlxD input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YhsN eligible start(lower+1) ->forall sc,reached QG.entry_call start YcS sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yal entered ->
evaluate(Qc1.fresh_tx_call,entered)=(None,fresh) ->
caller_path Ym0 YcS sc(Yde false)fresh ->YlxB sc.
Proof.
intros Eligible D start U P Res sc Site Time entered fresh Renter Fresh0 Path0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhrq input ctxt s0 k sc(lower+1)D U P Site Time)
as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekL input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y8Y input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhp1 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexi input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yf3 b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YP6 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YW1 start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXh input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yak _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yak _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydj Yn5=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj2,b)=(None,bret) ->lower+1<=clock bret ->
(Yf3 b bo arr pl rows n bs ws b/\YjN b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws bret/\YjN bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj2 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y13 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkH b Yjl h ->evaluate(Ygr,h)=(None,hret) ->lower+1<=clock hret ->
(Yf3 b bo arr pl rows n bs ws h/\YjN h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws hret/\YjN hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjl h Ygr h).
{ change(reached(Seq Ygr YhJ)h Ygr h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y13 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->lower+1<=clock init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(Yhs6 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(Yexw b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo)
by(intros init R;pose proof(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhrr start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfG start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yal x ->lower+1<=clock x ->
Yf3 b bo arr pl rows n bs ws x/\YjN x bs bo).
{ intros x Rx Tx.
exact(Yexv start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->Yf3 b bo arr pl rows n bs ws u ->Yf3 b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey3 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yal pre ->lower+1+1<=clock pre ->
YkF bo arr pl rows n bs(fun c=>c=ws)pre ->YjN pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhrv input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(YlxC input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time entered fresh Renter Fresh0 Path0).
Qed.

Theorem YlxE input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yhu start(lower+1) ->forall sc,reached QG.entry_call start YcS sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yal entered ->
evaluate(Qc1.fresh_tx_call,entered)=(None,fresh) ->
caller_path Ym0 YcS sc(Yde false)fresh ->YlxB sc.
Proof.
intros D start U P Res.
refine(YlxD input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTB input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQn YkN sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhi0 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yhhg YkN sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qdy6.

Module Qdy7.
 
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

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 QkA Qce Qjt QZ QlN QjU QaF QbM Qaj QmU QqQ Qiy QoB Qq5 QbI QaU QQ QbT QaL Qns Qdk Qk1 Qab Qai QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Qik Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa QN QG Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH QxV Qln QcUh QcUg QbBD QbBK QbVq.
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
Import QFa QbWR QbWT QxJ Qbe9 QI0 QbeB Qar QT Qah Qci Qjt QZ Qap QjU QaF Qaj QaC QaU QQ Qab QdW Qj4 QwJ QdG Q48 Qaf Qao QJ Qbw Qag QhH Qvu Qqy QX7 Qaa QN QdF QG QkT QmR Qk6 Qas QOu Qcf1 QaV QcR Qe2.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import QT QU Qax Qdv QdG Qaf QN QHM Qa6i Qa6r Qa2j QaAK Qgw Qbl Qbx Qdan QkT Qj4 QaU QacM Qbg Qag QdZw Qln QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
Import ffi.
Import List.
Import QcHK QcI7 Qct Qar Qxk QcHU QaY QdH Qfk Qdn QdG Qac Qb7 Qa7 QqR QcHS QcHY QcHZ QcHa QcHb QcHd QeC Qj3 QOE QdX Qaq Qas QcHe QcHf QcHg QcHi QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK Qik QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag Qer QoF QnX QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ QcI2 QcI3 QZr Qud QcI4 QcI5 QcI6 QcHc QHa QaW Qee QlF Qg6 Qad.
Import Parameters SourceSemantics.
Import Qcdc QeC Qjj QcI3 QcHz QAi QcHT QcHZ QcHU QcI7 QcI4 QcI5 QcDy QcHb QcI2 QcHN Q0n QcHO Qer QZr QwO QcFy QcdW QcdX QcdZ Qcde QlU QbRR QcI8 QEH QcHA QcH9 Qau QL9 QT9 Q6R QcoG Qd4w QPS QYW Qd2E Qd2V Qkx QQg QcPi QRv QCu QdC Qfn QaNZ Qg7 QcHK QcI6 QcHj Qd55 Qd58 Qd59 Qd5A QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK Qik QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import Qac QQx Q4y Qbh Qew Qcy QqR Qxv QjH QZb Q2z QZ QWM QNJ QNs QcR Qbw QbX Qaa Qtm Qqv QCk Qah Qce QJJ QaF Qa6 Qau Qda QmU QXw Qq0 QeC Qd5D Qde QcHj QdK Qik Qer QlU Qd55 Qd5A Qd5E Qd5H QxV QdD QIc QWh Qkx Qcf Qd5k Qd5l.
Import panLang.
Import QbNp QkT QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK Qik QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import panLang.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qik Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA QaO QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QZ QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU Qci6 QcHM QOE Qas Qar QdD Qci7 QUd QeC Qcf2 QX7 QkT Qci QaU Qbp Qad Qae QbR QcUg QcUh.
Import HostMemory.
Import alignment.

Import Qd5m QSO Qdao Q1g QX7 QOE QcUh QcUg QacM Qbw Qbg QOu Qcf1 QaV QUd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 

 
Theorem YlxF(Reg:T->Prop) (p z x:T)r lower site args:
(forall a b,mapped a ->Yle a b ->Reg a ->Reg b) ->
mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->lower<=clock z ->
YSJ Reg p lower(strlit "move_ether") ->YSJ Reg p lower(strlit "emit_transfer_log") ->
reached prologue p site x ->YN site(strlit "run_precompile")args ->Reg x.
Proof.
intros Frame Mp Init Run Time Move Emit At Here.
set(Tracked:=Yin9 Reg).
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Yksx as(Closed&Prefix).
set(Inv:=fun s:T=>forall v,Yy v=Yy s ->memaddrs v=memaddrs p ->be v=be p ->Tracked v).
assert(End:Inv x).
{ refine(QacM.reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue p
Inv _ _ _ Closed prologue Prefix p site x(proj1 Mp)(reached_root _ _)_ At Mark).
- intros s t Same Prior v Eq Dom Byte;exact(Prior v(eq_trans Eq Same)Dom Byte).
- intros q Pure u o t Now Prior RunQ _ v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
exact(Ydk _(@YbQ HostMemory.HostMemory 3)q Pure u t o(YP _ _(proj1 Mp)_ _ Now)RunQ).
- intros q f args0 Ok Called u b ls rt o t Now Prior Enter RunQ Flow.
pose proof(path_mapped _ _ _ _ Mp Now)as Mu.
pose proof(YbK _ _ _ _ _ _ _ _ _ Now Called Enter)as Visit.
destruct(evaluate_invariants _ _ _ _ RunQ)as(Dom1&_&Byte1&_).
pose proof(YbD _ _ _ _ Visit)as Dom0;pose proof(reached_byte_order _ _ _ _ Visit)as Byte0.
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+intros v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
destruct Enter as(vs&Args&Look&Tick);pose proof(proj1 Mu)as Cu;rewrite Cu in Look.
exact(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t o Cu RunQ).
+apply bool_decide_spec in M;subst f.
pose proof(YaO _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(YinB Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Move q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(YinC Reg t v);[|exact(YinA Reg t(YQ _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
+apply bool_decide_spec in M;subst f.
pose proof(YaO _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(YinB Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Emit q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(YinC Reg t v);[|exact(YinA Reg t(YQ _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
- intros v Eq Dom Byte;apply(YinC Reg p v);[|exact(YinA Reg p Mp Init)].
split;[exact(f_equal snd Eq)|split;[exact Dom|split;[exact Byte|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]]. }
exact(YinB Reg Frame x(End x eq_refl(YbD _ _ _ _ At) (reached_byte_order _ _ _ _ At))).
Qed.

 
Theorem YlxG input ctxt s0 k cut(x en fin:T)r ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
setter_tables_from start(clock(x)) ->
cut+1<=clock x ->2<=clock x ->YjXf start(clock x-1) ->
reached QG.entry_call start Ycg x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypx x ev rec ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->cut<=clock fin ->
Yj en ev 112=Word msg ->~Yiw en msg ->
Yfvq en.
Proof.
intros D start U P Setters Cut Two(Systems&Txs&Res&Au)Origin Visit Frame Root Fr Floor Gap Run Time Ptr Busy.
assert(E:exists low,clock x=low+1+1)by(exists(clock x-2);lia).
destruct E as(low&E).
assert(E1:clock x-1=low+1)by lia.
rewrite E1 in Systems,Txs,Res,Au;rewrite E in Setters.
assert(U0:YD QG.entry_call start(low+1))
by(intros q a f args b ls sh C S A E0 B;exact(U q a f args b ls sh C S A E0 ltac:(lia))).
assert(P0:YC QG.entry_call start(low+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Index:Yhsx en msg).
{ refine(YjXe input ctxt s0 k low x en ev rec msg D U0 P0 Systems Txs Res Setters Au ltac:(lia)Origin Visit Frame Root Fr Floor Gap Ptr Busy). }
assert(Ev:YF en ev)by(change(YF(Yl en)ev);rewrite Frame;exact(proj1 Root)).
exact(YjXH input ctxt s0 k cut en r fin ev msg D U P Visit Run Time Ev Fr Ptr
(Yhsy input ctxt s0 k en msg D Visit Index)).
Qed.

Theorem YlxH input ctxt s0 k cut x en r fin ev rec(Reg:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start cut ->
cut<=clock x ->reached QG.entry_call start Ycg x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin ->
(forall m,Yj en ev 112=panSem.Word m ->~Yiw en m ->Yfvq en) ->
(forall s,Reg s ->exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall s t hp top,mapped s ->table_heap_frame s t hp top ->
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->
YSJ Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run NoErr TimeFin Raw Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&_).

assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSg input ctxt s0 k x cut D U P(YiT _ _ Setters) (proj1 Auth)Time At)
as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YP _ _ C0 _ _ Site).
destruct(YiSi input ctxt s0 k x cut D U P(YiT _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgM en ev(rec+n2w 16)%w).
{ apply(Ytv x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0H start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->Ywz en cell).
{ intros cell Later.
destruct(classic(Yiw en msg))as[Quiet|Busy].
{ destruct(Yays en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yhsu en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yd7(w2n w)(globals en) ->Ywz en w).
{ exact(Raw msg eq_refl Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:YgM caller ev(rec+n2w 16)%w).
{ apply(Ytv en caller ev _ Fr FreshEn).
intros w Later.
refine(YWB input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YP _ _ Ce _ _ Hit)as C.
assert(A:YF caller ev).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcF caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yirk input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.

 
Theorem YlxI input ctxt s0 k cut x en r fin ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Yii start cut ->
cut<=clock x ->reached QG.entry_call start Ycg x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin ->
Yj en ev 112=panSem.Word msg ->(~Yiw en msg ->Yfvq en) ->
forall a,w2n ev<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P Setters Auth Time At Evx Curx Site Frame Run NoErr TimeFin Ptr Above a High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(M:mapped start)by exact(conj C0(YR guestAst _ s0 D)).
destruct(YiSg input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)
as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(YiSi input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgM en ev(rec+n2w 16)%w).
{ apply(Ytv x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0H start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Slot:memaddrs en(ev+n2w 112)%w).
{ exact(QRO.Yg1P en ev Men Fr 112 ltac:(lia)eq_refl). }
assert(Move:forall w,w2n rec+16<=w2n w ->Ywz en w).
{ intros w Hw;destruct(classic(Yiw en msg))as[Quiet|Busy].
- intros site caller args b ls rt Ac Call _;exfalso.
exact(Yhsu en caller site args ev msg(proj1 Men)Even Slot Ptr(proj2(Yays en fin ev msg r Even Ptr Run NoErr))Quiet Ac Call).
- refine(Above Busy w ltac:(lia)_).
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
assert(Emit:forall site y args,reached prologue en site y ->YN site(strlit "emit_transfer_log")args ->YgM y ev(rec+n2w 16)%w).
{ intros site y args Ay Call;apply(Ytv en y _ _ Fr FreshEn);intros w Later;rewrite Tag in Later.
refine(YWB input ctxt s0 k en y site w cut D Site _ _ Ay(ex_intro _ args Call)).
- rewrite Run;exact TimeFin.
- intros p u args0 b ls rt r0 z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r0 z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter RunC FlowC;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t RunC FlowC).
- exact(YfTH input ctxt s0 k en site caller args b ls rt ev(rec+n2w 16)%w a D C0 Site Even Fr ltac:(lia)High
Emit Ac Call Enter o t RunC FlowC).
Qed.
End Qdy7.

Module Qdy8.
 
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde Qcf QaV QH0 Qdy5 Qdy6 Q9A Qb1J Qb1I Qdi.
Theorem YlxJ:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en site,reached QG.entry_call start Yal en ->
reached Yal en YcS site ->1<=clock site ->YlxB site).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&_)start en site Top Path Time.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).

destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Top))Path eq_refl)as Way.
rewrite Yh9W in Way.
destruct(Y0F _ _ _ _ _ _ Way Yh9X)as(mid&Ev&R).
refine(YlxE input ctxt s0 k 0 D U1 P1 Res site(Yn _ _ _ _ _ _ Top Path)_ en mid Top Ev _).
- lia.
- exact(Yh9V YNY Ym0 _ _ _ _ R Yh9Y Yh9a).
Qed.
End Qdy8.

Module Qdy9.

Import QlJ Qdy Qfo QiS QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD QzF QCf Qy5 Qea Qbx QDl QBG QbX Qbu Qzr Qmd QcI QD2 Qaa.

Import QaM Q17 Qzt QaCr QaCs Qpy Qud Q5W Qhu Qe6.

Import Qva QbC QPA QD9 Qcn Qde QaI Qap QcB Qab Qan Qao Qai QaQ Qaj Qau Qjy Qiy QcoA Qpx QwM Qdi Qdn Qaw QEg Qky Qeb QayJ QfF QFy QxJ QbR QjP Qah QbG QiC QQb QaY QaN QQ Qi1 QdN Qfk QmI Qbv QuJ QJ QcW QN Qad Qbp Qbi Qtc Qae QrA QAW QYe Qb31 QQg QhQ Q7F QqP QTo Qmb QaR QdA QcGA QcGI QcGC Qac QdC QJ5 QaC QcG6 QcG9 QcG5 QcGJ QYg Qb3k QTd QbQN Qag QcGK QcGl QNS QZ QY QU QsI QcG8.
Import panSem.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.
Import QCR Qb3M Qaj QiD QMD QTT QcGm QDn Qaz.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf QmR Qk6 Qas Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY QHa Qud QwM Qgx QbV QcoC QcoB Qwy QagU QCy QiI QRd QcoD QH0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).

 
Definition range_creation_seat(start mid:S)msg:Prop:=
exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),
(Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\
(w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\w2n arr+128<=floor) /\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\
w2n msg+176<=w2n packet/\
YBX mid bs tx log msg fence first(Yah base packet stop) /\
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yah base packet stop)packet(w2n stop-w2n packet).

Lemma range_seat_data(start s t:S)msg:
mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yeoo s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|
exact(YhpC s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold Ybt in*;now rewrite Gl|].
split;[apply(Yhp7 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YIn s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg5L s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.

 
Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->
Ye7 YhT Y1l Yu5 p=false ->
reached QG.entry_call start p en ->Ygm start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Yn0(strlit "process_message").
Definition before_creation:=outside_names(map strlit
["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:
forallb(cut_entry YhT creation_child_mark before_creation)(functions guestAst)=true/\
Ye7 YhT creation_child_mark before_creation QG.entry_call=true/\
Ye7 YhT creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start creation_body en ->Ygm start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.

Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->
reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->
QJ.entry_call caller(strlit "account_deployable")YD5 deploy ls rt ->
evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->
range_creation_seat start mid msg/\memory mid(msg+n2w 96)%w=memory caller(msg+n2w 96)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qau.Yae _ _ _ D)as B.
destruct(Yj0l start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YP _ _ C _ _ W)as Cw.
pose proof(YaE _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdV _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YH7 start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0k w caller msg ptr Cw Mw(YZP u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Ypq u msg).
{ apply(Ybdl start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YZP u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YLG w caller YdI hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YAO key(Reflected key In)w caller YdI hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yo in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbD _ _ _ _ At),(YbD _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yj u msg 24=Word(n2w 0)).
{ pose proof(Yj0m w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YMY(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y8K u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base
Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd0 caller bs tx msg fence first(Yah base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(Y8J start w C W)as(d&Init&From).
pose proof(YP _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yak _ _ JK _ _ _ _ Codeq StableJ(Yn _ _ _ _ _ _ From Branch))),
<-(proj2(Yak _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiTe input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init
(Yn _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 96)%w=w2n msg+96)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Ygm start deploy x).
{ destruct(range_below_output start w Ybf C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhpB u caller(locals u)target bs tx msg fence first hp stop base(YP _ _ C _ _ At)
(Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yeon u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables
(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhpF u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhpG u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg5L u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj0q input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 96)%w)x mid val hp stop
D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)
ltac:(intros a ->;lia)
Incl
ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia])
(conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhp2 caller x bs tx msg fence first eq_refl SenderC)))))))
Below Ax Run Time Room ltac:(intros a ->;lia)
(Yf9 caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.

 
Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->
reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->
exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\
QJ.entry_call b(strlit "account_deployable")YD5 deploy ls rt/\
evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yy v=Yy mid.
Proof.
intros Map Site Msg;destruct(YeF _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call v)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qci.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.

Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,
reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->
QJ.entry_call s(strlit "account_deployable")YD5 p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->
memory mid(m+n2w 96)%w=memory s(m+n2w 96)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,
reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body en ->lower<=clock s ->
memory s(m+n2w 96)%w=memory en(m+n2w 96)%w.

Theorem range_deploy_returns_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qci.entry_body s _ _ _ _ _(YP _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.

Theorem range_prefix_returns_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdV _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbD _ _ _ _ Rx)|
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data)
(eq_trans(YbD _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&
(Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 96)%w=w2n m+96)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj0s input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 96)%w)en s packet stop
D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End Qdy9.

Module QdyA.
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY.
Local Opaque evaluate Yi guestAst.
Import QYA QdYT Qdy9.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yal sys).
Hypothesis Sources:Y9i start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->YWV s ptr.
Proof. intros T R N;exact(proj1(Yj0b start s ptr lower Map Sources(fun z=>Warm z ptr)T(YNZ _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yal sys Yhm wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Yj s msg 96=Yj wrapper base 96.
Lemma route_low s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")msg ->YWV s msg/\low s msg) ->
reached Yal sys(YqY(strlit "process_message"))last ->Ya last(strlit "msg")msg ->
low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_no])Yhm entry(YqY(strlit "process_message"))last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YUP entry u p C Prefix)as(Slot& ->);apply YbS8 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypq entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p entry u _ msg C Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")m ->YWV s m) ->
reached Yal sys creation_call last ->Ya last(strlit "msg")msg ->
exists en,clock last<=clock en/\reached Yal sys Yhm en/\Ya en(strlit "msg")msg/\Yj last msg 96=Yj en msg 96.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YNZ _ _ Top _ _ At0)as At.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypq en msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->
reached Yal sys Ye1 s ->Ya s(strlit "msg")msg ->
exists en,clock s<=clock en/\reached Yal sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 96=Yj en msg 96.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YNZ _ _ Top _ _ R0)as R.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Yl6 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Ytx _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0y _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yal sys Ych s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 96=Yj v msg 96)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdyA.

Module QdyB.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS QcT8 Qfk Qdn QaY Qa7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM QBA QaA QaL Qai.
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
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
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
Import QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QQ Qau Qaj Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar Qa8 QaC Qa7 Qaz QeG QN QT Qcc QgE Qic Qad Qb0Y Qdn QaY QQs Qh4 QJ Qaf QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QI2 QaCt Qw0 Qdi Qdn Qdk QbE QcUZ QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n Ql9 QcUY Qco4 QaY QYW QcT8 Qb0Y QYA QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde Qcf QaV QH0.

Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdYU QdZ8 QdZC QeO Qfm QiJ QeM Qcn Qde Qcf QaV QH0 Qdy5 Qdy6 Q9A Qb1J Qb1I Qdi Qdva Qdy8 QdyA Qdy9 QdYT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 

 
Theorem YlxK(start sys proc:T):mapped start ->
reached QG.entry_call start Yal sys ->reached Yal sys Ych proc ->
exists e m sc,reached Yal sys Yhm e/\Ya e(strlit "msg")m/\
reached Yal sys YcS sc/\Ya sc(strlit "m")m/\memory e=memory sc/\clock proc<clock sc.
Proof.
intros M Top At.
pose proof(YP _ _(proj1 M)_ _ Top)as Cs.
assert(Up:exists e,reached Yal sys Yhm e/\clock proc<=clock e).
{ destruct(Ylte _ _ _ _ _ sys proc process_callers Cs At eq_refl(Ykzg start sys(proj1 M)Top _))as(c&u&m&ls&In0&Rc&Mc&Me&Enter&Ee&CE).
pose proof(YaE _ _ _ _ CE)as T1.
destruct In0 as[<-|[<-|[]]].
- destruct(Ykzi start sys(proj1 M)Top _ _ _ _ _ child_route_checked Rc eq_refl)as(en&R0&Steps).
pose proof(YMo _ _ _ _ _ Steps)as T2.
destruct(Ylte _ _ _ _ _ sys en creation_callers Cs R0 eq_refl(Ykzg start sys(proj1 M)Top _))as(q&v&m1&ls1&In1&R1&_&_&_&_&CE1).
pose proof(YaE _ _ _ _ CE1)as T3.
destruct In1 as[<-|[]].
destruct(Ykzi start sys(proj1 M)Top _ _ _ _ _ create_route_checked R1 eq_refl)as(e&R2&Steps2).
pose proof(YMo _ _ _ _ _ Steps2)as T4.
exists e;split;[exact R2|lia].
- destruct(Ykzi start sys(proj1 M)Top _ _ _ _ _ ordinary_route_checked Rc eq_refl)as(e&R0&Steps).
pose proof(YMo _ _ _ _ _ Steps)as T2.
exists e;split;[exact R0|lia]. }
destruct Up as(e&Re&T1).
destruct(Ylte _ _ _ _ _ sys e route_callers Cs Re eq_refl(Ykzg start sys(proj1 M)Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Ykzn start sys(proj1 M)Top sc Rc)|].
exists e,m,sc.
split;[exact Re|split;[exact Me|split;[exact Rc|split;[exact Mc|split;[subst e;reflexivity|]]]]].
destruct Enter as(vs&_&_&Tick).
subst e;change(clock proc<=clock sc-1)in T1;lia.
Qed.

Theorem YlxL:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall sys proc msg,reached QG.entry_call start Yal sys ->
reached Yal sys Ych proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->
exists n,Yj proc msg 96=panSem.Word n/\w2n n<=262144).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ YfK YlxJ)))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Lengths)start sys proc msg Top R N Cut.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qau.Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
set(lower:=0+1).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YLH start lower M(Yae _ _ _ D)U1 P1)as Sources.
assert(Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
destruct(YlxK start sys proc M Top R)as(e&m&sc&Re&Me&Rsc&Mc&Mem&Tsc).
destruct(QdyA.process_exact start sys lower M Top Sources Warm
(Qdy9.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)
(Qdy9.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)
e m Re Me proc msg Cut R N)as(-> &Cell).
destruct(Lengths sys sc Top Rsc ltac:(lia))as(m1&Mc1&n&Cn&Short).
unfold Ya in Mc,Mc1;rewrite Mc in Mc1;injection Mc1 as<-.
exists n;split;[|exact Short].
rewrite Cell;unfold Yj in*;now rewrite Mem.
Qed.
End QdyB.

Module QdyC.
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yal sys ->
(forall proc msg,lower<=clock proc ->reached Yal sys Ych proc ->Ya proc(strlit "msg")msg ->YbQT proc msg/\Ybi proc msg 40<=budget) ->
lower<=clock s ->reached Yal sys prepared s ->YiSS budget start s.
Proof.
intros D start Top Fund Time Site0;pose proof(YNZ start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(Ykzo start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YNZ start sys Top _ _ At0)as At;pose proof(YNZ start sys Top _ _ Enter0)as Enter.
destruct(Ykzp start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbQU proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybi en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybi,Yj;rewrite Memory;exact Amount. }
pose proof(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeE input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeE input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiSO en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yy v=Yy z ->YiSP v child rec gas).
{ intros v Eq;apply(YiSQ v child rec gas(YyR z v _ _ _ Eq Credit)).
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaN YI preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YBd u s work(YP _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->YYW start lower ->
Yiu start lower ->
reached QG.entry_call start Yal sys ->
budget<=16777216 ->
(forall proc msg,lower<=clock proc ->reached Yal sys Ych proc ->Ya proc(strlit "msg")msg ->Ybi proc msg 40<=budget) ->
forall h,lower<=clock h+1 ->reached Yal sys driver h ->
exists ev rec gas,gas<=budget/\ QqR.root_credit h ev rec gas.
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YLH start lower M(Yae _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjWi input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjWf input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Ykzc sys h(Ykze start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YNZ start sys Top _ _ At0)as At.
destruct(Ykzd sys x(Ykze start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiSS budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj13 start proc msg lower M Sources Warm Deploy Child Cut(YNZ start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct(YjWj input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)
as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOG z x ev rec w gas(YyR post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qb7.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QqR.root_credit last ev rec gas).
{ apply(Yj0d entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YjL x ev))as[Quiet|Busy].
- apply(YyR x t _ _ _);[|exact Launch].
exact(YdA9 x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj0f e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yl e));rewrite Frame;exact Mx).
assert(Ce:QqR.root_credit e ev rec gas)by(exact(YyR x e _ _ _(f_equal(@Yy _)Frame)Launch)).
exact(YyR e t _ _ _(Yj0g e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YA5 _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (Yn _ _ _ _ _ _ Act Inside)
Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(YyR last h _ _ _ End Final)).
Qed.
End QdyC.

Module QdyD.
 
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA QdyC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem launch_credit input ctxt s0 k(sys x:T)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->YYW start lower ->
reached QG.entry_call start Yal sys ->reached Yal sys Ycg x ->lower<=clock x ->
exists ev rec gas,gas<=30000000/\QqR.root_credit x ev rec gas.
Proof.
intros D start U P Pack Setters Auth Top At0 Time.
set(budget:=30000000).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YLH start lower M(Yae _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjWi input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YNZ start sys Top _ _ At0)as At.
destruct(Ykzd sys x(Ykze start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiSS budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N.
destruct(Yj13 start proc msg lower M Sources Warm Deploy Child Cut(YNZ start sys Top _ _ R)N)as(Op& [Small|Sys]);split;try exact Op.
- unfold budget;lia.
- unfold Ybi;rewrite Sys;unfold budget;change(30000000<=30000000);lia. }
destruct(YjWj input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)
as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOG z x ev rec w gas(YyR post z _ _ _ Same Fund)Geo Snap Store)as Launch.
exists ev,rec,gas;exact(conj Cap Launch).
Qed.
End QdyD.

Module QdyE.
 
Import Qb2w Qck1 Qck3 QHL QMP Q1h QcSJ Qbt QaH QsI QaR QLM.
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
Import QaA Qgd Qb8N QbR Qar QY QT QU QdC QbG QZ QaC QQ Qab QdA QJ Qac Qb9 QvV Qb8c QcJ Qb3m QiI Qb8O QiX Qaq QaQ Qad QaW Qct.
Import alignment.
Import QcjQ Qac.
Import lemmas.
Import QAF QSt QHL QMP Qth QkU QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqv QY QT Qah QbZ Qks QU QnP QyC QcR QbG Qce QZ Qap Qbh QiC QaF QfH QaU QQ QaL Qdk Qe3 Qv7 Q91 QzG Qab Qbn Qjs QBD Qeh Qao QJ QaV Qbw Qag QnK QeH Qh4 Qfc Qaa QaR QN QG QdQ Qad Qbi QEp QcCB Qcht Qchz QCu Qn7 QuL Qr0 Qae.
Import HostMemory.
Import QcTh QciW QayZ Qd5 Qaq QaW Qb9.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct QHL Qbp QaR QvV QQL Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Import Qbj QT.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct QHL Qbp QaR QvV QQL Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Import Qci0 QcjT Qnw QbN3 QQ Qaf Qaa QU QaO QbQ Qb8c QcjU Qb8a Qb2 Qoh Qb8A Qd5 QcTh QayZ Qa5 QRS Qbd QMP Q1h QSt QZN QcjV Qck3 Qck4 Qcjg QckJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[96].
 
Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {YiC:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yj s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=Yo3 s tx fence/\words_kept msg s.

Lemma message_words_keep(s t:S)msg:
(forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.

Lemma message_offset_bound i:List.In i message_offsets ->24<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:
Y7 s bs tx msg fence first owns ->Yo s hp ->
(forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(YlE s h hp Ptr H)as Eq;subst h.
unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->
(forall a,YB fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yj;apply K;unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YJ<=w2n tx) (s t:S):
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yeg tx log s ->(untouched_message msg)s tx fence ->
Yeg tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjg.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:
Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i) ->
Yeg tx log e ->(untouched_message msg)e tx fence ->
Yeg tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QSt.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
Y7 e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yeg tx log e ->(untouched_message msg)e tx fence ->
Yeg tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(QZN.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(YzU in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YJ3 in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owns bs 80 ->owns fence(w2n first-w2n fence) ->Yisy s in_block row dst key owns ->
owns tx 72 ->owns log YJ ->
Yeg tx log s ->(untouched_message msg)s tx fence ->
Yeg tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(QcjV.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(Yird s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:
Y7 s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log YJ ->
List.In row tx_rows ->record_offset row<>32 ->
Yj s tx(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yb5(record_key_size row)owns key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yeg tx log s ->(untouched_message msg)s tx fence ->
Yeg tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(Qck3.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(Yird s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YJ ->Ybt s log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yeg tx log s ->(untouched_message msg)s tx fence ->
Yeg tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybl s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YitE s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)
as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YU4 s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YMA s en bs tx msg fence first h top owns log YJ 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yo3 en tx fence).
{ destruct St as(St&_);refine(Yisv s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yj;apply Write;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))
as((Lf&Jf) &Sf).
split;[exact(conj(Yce fin t End Lf)(YBr fin t tx log End Jf))|].
change((untouched_message msg) (Yl t)tx fence);rewrite End.
exact Sf.
Qed.

Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:
Y7 e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
Yis8 e site bs tx msg owns ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yeg tx log e ->(untouched_message msg)e tx fence ->
Yeg tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yj;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(QckJ.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.

 
Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:
Y7 s bs tx msg fence first owns ->Yo s hp ->off<=168 ->~List.In off message_offsets ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(YlE s h hp Ptr H)as Eq;subst h.
unfold Yj;apply K;[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.

End Words.
End QdyE.
