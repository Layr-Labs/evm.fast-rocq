From Candidate Require Import ProofBatch0000 ProofBatch0074 ProofBatch0004 ProofBatch0161 ProofBatch0155 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0037 ProofBatch0010 ProofBatch0119 ProofBatch0014 ProofBatch0120 ProofBatch0017 ProofBatch0154 ProofBatch0025 ProofBatch0042 ProofBatch0035 ProofBatch0003 ProofBatch0040 ProofBatch0020 ProofBatch0012 ProofBatch0021 ProofBatch0044 ProofBatch0067 ProofBatch0009 ProofBatch0028 ProofBatch0023 ProofBatch0011 ProofBatch0029 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0008 ProofBatch0054 ProofBatch0051 ProofBatch0072 ProofBatch0013 ProofBatch0046 ProofBatch0036 ProofBatch0024 ProofBatch0018 ProofBatch0070 ProofBatch0079 ProofBatch0073 ProofBatch0064 ProofBatch0081 ProofBatch0052 ProofBatch0041 ProofBatch0095 ProofBatch0019 ProofBatch0043 ProofBatch0076 ProofBatch0104 ProofBatch0053 ProofBatch0128 ProofBatch0061 ProofBatch0034 ProofBatch0065 ProofBatch0049 ProofBatch0050 ProofBatch0022 ProofBatch0062 ProofBatch0063 ProofBatch0075 ProofBatch0066 ProofBatch0045 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0085 ProofBatch0093 ProofBatch0090 ProofBatch0089 ProofBatch0129 ProofBatch0138 ProofBatch0078 ProofBatch0125 ProofBatch0134 ProofBatch0118 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0132 ProofBatch0133 ProofBatch0126 ProofBatch0080 ProofBatch0077 ProofBatch0123 ProofBatch0124 ProofBatch0087 ProofBatch0131 ProofBatch0135 ProofBatch0139 ProofBatch0092 ProofBatch0099 ProofBatch0082 ProofBatch0084 ProofBatch0091 ProofBatch0083 ProofBatch0088 ProofBatch0100 ProofBatch0101 ProofBatch0098 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0097 ProofBatch0116 ProofBatch0117 ProofBatch0127 ProofBatch0112 ProofBatch0113 ProofBatch0111 ProofBatch0137 ProofBatch0130 ProofBatch0142 ProofBatch0145 ProofBatch0152 ProofBatch0141 ProofBatch0153 ProofBatch0151 ProofBatch0157 ProofBatch0146 ProofBatch0140 ProofBatch0159 ProofBatch0015 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0158 ProofBatch0156 ProofBatch0160 ProofBatch0103 ProofBatch0096 ProofBatch0102 ProofBatch0094 ProofBatch0144 ProofBatch0150.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang pan_simp pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters SourceDeclarations.
From Stdlib Require List Relations ZArith Lia.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.
Module QdVN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QeQ.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN.
Local Opaque Yi guestAst.
Import Qfj QAY.
Local Opaque evaluate.
Import QaP Qkn QdVM Qao QlU Qv8.
Definition copy:=Eval vm_compute in 38+96*thin_ticks.
Definition zero:=Eval vm_compute in 36+65*thin_ticks.
Lemma YZS F:@YN9 F(fact "memcpy" copy).
Proof.
refine(QlU.named "memcpy" (Yh guestFn_memcpy)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(YaE8 YA _ _ _ s k(proj1 memory_loop_prices)W).
pose proof(thin_budget _(proj1 checked_memory_routines) (proj1 actual_scans)s D).
change copy with(38+96*thin_ticks);lia.
Qed.
Lemma zero_bound F:@YN9 F(fact "memzero" zero).
Proof.
refine(QlU.named "memzero" (Yh guestFn_memzero)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(YaE8 YA _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(thin_budget _(proj2 checked_memory_routines) (proj2 actual_scans)s D).
change zero with(36+65*thin_ticks);lia.
Qed.
Print copy.
Print zero.
End QdVN.
Module QdVO.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qay QbM QaP.
Open Scope N_scope.
  Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price final(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut -> (forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>final end) /\ match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=final+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End QdVO.
Module QdVP.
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
Import QaY Q8F Qao Qay QT QaC QN QYQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaAz QlV.
Lemma Yl5X {F} (s:state 64 F)e v:eval s(LoadByte e)=Some v ->exists x:word 8,v=ValWord(w2w x).
Proof.
cbn[eval];destruct(eval s e)as[[[w]|ps|nm ps]|];try discriminate.
destruct(mem_load_byte _ _ _ _)as[x|];try discriminate;intros[= <-];exists x;reflexivity.
Qed.
Lemma Yl5Y {F} (s t:state 64 F):evaluate(YIn,s)=(None,t) ->eval s Ya5K=Some(ValWord(n2w 0)).
Proof.
intro E;pose proof E as D;rewrite diff_structure in D.
destruct(Yd3 _ _ _ _ _ _ D)as(v&u&V&_).
assert(P:exists x y:word 8,v=ValWord(n2w(N.lxor(w2n x)(w2n y)))).
{ unfold Ya5K,probe in V;cbn[extra.OPT_MMAP eval]in V.
destruct(eval s(LoadByte Ya50))as[a|]eqn:A;[|cbn[eval]in A;rewrite A in V;discriminate V].
destruct(eval s(LoadByte(Op Add[local_arg "b";local_arg "i"])))as[b|]eqn:B;[|cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V;discriminate V].
assert(R:eval s(LoadByte Ya50)=Some a)by exact A.
cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V.
destruct(Yl5X _ _ _ R)as[x ->];destruct(Yl5X s(Op Add[local_arg "b";local_arg "i"])b B)as[y ->].
exists x,y;change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some v)in V;injection V as<-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
destruct P as(x&y& ->);destruct(decide(x=y))as[->|Ne];[now rewrite N.lxor_nilpotent in V|].
exfalso;exact(YbYg _ _ _(YbYj _ _ Ne)V E).
Qed.
Lemma Yl5Z {F}(s t:state 64 F)j:evaluate(YIn,s)=(None,t) ->source_work YA YIn s=Some j ->j<=22.
Proof.
intros E J;rewrite QbM.YaO,diff_structure in J;cbn[work_layer]in J.
rewrite(Yl5Y _ _ E)in J.
set(mid:=set_var(strlit "x") (ValWord(n2w 0))s)in*.
assert(Skip:evaluate(If branch_guard Ya5L panLang.Skip,mid)=(None,mid)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(evaluate(panLang.Skip,mid)=(None,mid));rewrite evaluate_eqn;reflexivity. }
unfold mid,set_var in Skip;rewrite Skip in J.
cbn[work_layer]in J.
assert(G:eval mid branch_guard=Some(ValWord(n2w 0)))by reflexivity.
unfold mid,set_var in G;rewrite G in J.
rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[negb work_layer Ya5M]in J;injection J as<-;vm_compute;discriminate.
Qed.
End QdVP.
Module QdVQ.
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
Import Q8F Qbn Qbx QQ Qew Qao QT Qlw Qn0 QN QYQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfj QdVO QdVP.
  Definition Yl5a:=1+Yko 1.
Theorem Yl5b {F}:@Yb1 F YA(Yh guestFn_htab_first_diff) (236+26*Yl5a).
Proof.
intros s r t k M E Ok Work.
replace(236+26*Yl5a)with(2+(234+26*Yl5a))by lia.
eapply(Ypt(strlit "i")One(Const(n2w 0))_ s t r k(234+26*Yl5a));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as<-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
replace(234+26*Yl5a)with(1+((229+26*Yl5a)+4))by lia.
refine((Yr1 st(While Ya5I YIn) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (229+26*Yl5a)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(rank:=fun p:state 64 F=>1+Ya55 p 1).
assert(B:total<=229+26*rank st).
{ refine(ranked_last_work YA Ya5I YIn(fun p n=>mapped p/\ n=rank p)22 225 _(rank st)st res fin(conj M eq_refl)Loop Nt total W).
intros p n v out mid(Map& ->)Guard Nz Cl Body GoodBody.
split.
*intros j J;pose proof(YaJs _ 8 _(eq_refl:YaJr YIn 8=Some 225) (Ya4T _ _ Ya5R) (dec_clock p)_ _ _ Map Body GoodBody J)as Exp.
destruct out as[oo|];[destruct oo|];try exact Exp.
all:destruct(Ya5S(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[Nor _];try discriminate;exact(Yl5Z _ _ _ Body J).
*destruct out as[oo|];[destruct oo|];try solve[unfold rank;lia].
all:destruct(Ya5S(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[_ Less];exists(rank mid);split;[unfold rank;apply N.add_lt_mono_l;exact Less|split;[exact(YI _ _ _ _ Body Map)|reflexivity]].
}
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Yl5a;apply N.add_le_mono_l;unfold Ya55,Yko.
destruct(eval st Ya50)as[[[w]|xs|nm xs]|];try lia. unfold Yye;rewrite !N.div_1_r;lia.
- intros mid _ res fin val _ _ Ret;rewrite QbM.YaO in Ret;now injection Ret as<-.
Qed.
End QdVQ.
Module QdVR.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx QJ Qhj Qqj Qa8 Qpk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJp Qqx QdVN QdVQ.
Definition setters:=List.fold_left YkO1(List.map strlit["htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"]) (header_table|+ (strlit "memcpy",QdVN.copy) |+ (strlit "htab_first_diff",236+26*Yl5a)).
Lemma Yl5c F:@Ydq F(YaI setters).
Proof.
assert(C:Yky(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yh guestFn_memcpy)One)by look_up.
assert(D:Yky(strlit "htab_first_diff") [(strlit "a",One);(strlit "b",One);(strlit "key_len",One)] (Yh guestFn_htab_first_diff)One)by look_up.
unfold setters;apply YkO4.
exact(YlX _ _ _ _ _ _(YlX _ _ _ _ _ _(YkYC F)C(YZS F _ _ _ C))D Yl5b).
Qed.
Definition Yl5d:=normal_quote_using Yhwm(YaI setters) (Yh guestFn_htab_set).
Definition YJ9:=Eval vm_compute in match Yl5d with Some v=>v|None=>0 end.
Print YJ9.
Lemma YWs F:@Yb1 F YA(Yh guestFn_htab_set)YJ9.
Proof.
refine(YCj _ _(Yl5c F)_ _ Yhwn _).
vm_compute;reflexivity.
Qed.
End QdVR.
Module IRSeedRate.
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
Import QbT QaP QeQ QU Qay QbM Qao QbA QT QN QQ Qfj Qj4 Qds Qg3 QrN Qqx Qrl QjE Qa8 Qbn QcJe Qe4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
  Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Ydq F l ->(forall n,q=Some n ->@Yb1 F YA(body_of f0)n) ->@Ydq F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Definition set_literal:N:=6349299548827.
Lemma set_literal_sound {F}:@Yb1 F YA(Yh guestFn_htab_set)set_literal.
Proof. exact(QdVR.YWs F). Qed.
Definition table_lookup:=with_price Yhwo(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Ydq F table_lookup.
Proof. apply with_price_sound;[exact Yhwp|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=11617701800581.
Lemma ensure_checked:Ym4 table_lookup 2(Yh guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yh guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Ydq F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(YaIV _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->Ym4 ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Ye4 n).
Proof.
intros D Q L;eapply Yt8;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(YaIV _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.
Definition Yl5e p:=match Ym4 ensure_lookup 2(Yh p)with Some k=>k|None=>0 end.
Definition read_cost:=Eval vm_compute in Yl5e guestFn_add_storage_read.
Definition touch_cost:=Eval vm_compute in Yl5e guestFn_add_touched_account.
Print read_cost. Print touch_cost.
Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Ye4 read_cost).
Proof. eapply(counted_spec _ _ _(Yh guestFn_add_storage_read));[found|found|apply N.le_refl]. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Ye4 touch_cost).
Proof. eapply(counted_spec _ _ _(Yh guestFn_add_touched_account));[found|found|apply N.le_refl]. Qed.
End IRSeedRate.
Module QdVS.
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
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds Qg3.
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
Import QN QT QU Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW QcJN.
Import QZ7.
Import QcJQ.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QJ.
Import QrN Qrl QcJe QcJg QnR QcJm QcJl QcJn QcJo QcJp QcJw Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import IRSeedRate.
Definition list_table:Qds.specs:=[ (strlit "htab_item",Yhxq);(strlit "add_storage_read",Qg3.Ye4 read_cost); (strlit "add_touched_account",Qg3.Ye4 touch_cost)].
Lemma list_table_ok F:@Qds.specs_ok F list_table.
Proof. unfold list_table;repeat apply Qds.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply Qds.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost(n:N):N:=10+scan_rate*(n+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit -> (forall k,k<=scan_cost(w2n cap) ->kx k) ->(forall l w' k,k<=scan_cost(w2n cap) ->kn l w' k) -> (p=list_loop 0/\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1/\src=strlit "ar" /\name=strlit "s2") ->goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(Ye2(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
3:apply(Ye2(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i& -> &Ih&Co);unfold list_table;reduce;unfold scan_cost,scan_limit in*.
all:split;[apply Hx;unfold after,scan_rate in*;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in*;lia.
all:destruct(QcJg.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=step_word i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in*;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in*;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->Qds.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in*.
destruct(Yc8 x(strlit "i"))as[->|_];[congruence|destruct(Yc8 x(strlit "cap"))as[->|_];[congruence|destruct(Yc8 x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->w2n cap<=scan_limit ->Ybq s read_loop(scan_cost(w2n cap)).
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(Qg3.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->w2n cap<=scan_limit ->Ybq s touched_loop(scan_cost(w2n cap)).
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(Qg3.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End QdVS.
Module QdVT.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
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
Import QN QT QU Qaa Qbe Qf0 QZ Qag QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qkk QG.
Import QN QT QU QZ Qaa QQ Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qao Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QeS QwW QcJN.
Import QZ7 Qau.
Import QcJQ.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QcJc QH7 Qag QJ.
Import QrN Qrl QcJe QcJf QcJh QnR QcJk QcJl QcJn QcJo QcJp QcJw QKR Qn0 Qao Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdO Q0F QdId QdIe QdIf.
Local Definition sourceBase:N:=2701131776.
Import QdIg QdIj QdJV QdJW QdUt QdUz QdVK.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcW s hp tab segs recs zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(YauF _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")QdUz.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdIh.specs_ok list_tail s count_table.
Proof. intros A;refine(QdIh.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdIh.YkMS _ _ _(QdIf.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit) ->Ybq s list_tail few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(Yhso F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdIj.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgM;rewrite<-Wm;unfold Yl in Slot;rewrite Slot;exact Le.
Qed.
Import QdVS.
Definition few_scanned_cap:N:=scan_cost 1966078+scan_cost 0+few_tail_cap+28.
Lemma limit_cast(s:state 64 F)p a b:Ybq s p a ->a<=b ->Ybq s p b.
Proof. intros B C r t k E Nt W;exact(N.le_trans _ _ _(B r t k E Nt W)C). Qed.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24: (forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Yqa X en hp acc rows R out Q ->YA3 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yo r8) ->Yl en bs 24=Word(Yo r24) ->YaB en hp r8 ->YaB en hp r24 ->Yaw r8=20 ->Yaw r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->Yl en(Yo r8)24=Word c8 ->w2n c8<=scan_limit ->Yl en(Yo r24)24=Word c24 ->w2n c24<=scan_limit ->w2n c8+w2n c24<=1966078 ->Ybq en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24 Joint.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJx.YhyD in*;unfold QcJx.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply limit_cast.
apply YQx;intros sr E1.
pose proof(QcJx.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yo r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJx.one_shape _ _ _ E1)))as At1.
apply YQx;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJx.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yl en(Yo r24)24)=ValWord c24);refine(Yhup _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply YQx;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YOC X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yo r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Yr1;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YhwA X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJx.YhyC in*;apply YQx;intros ar E5.
pose proof(QcJx.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yo r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJx.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yl s4(Yo r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yo r8)88)by(unfold YV,YIi,Yr5;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YOC X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yo r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yl s5(Yo r8)24=Word c8)by exact Head.
clearbody s5;apply Yr1;[apply YkMJ|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Yr1;[apply YkMJ|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YF2 _ _ _ _ A6)as(c6&E6& ->);destruct(YF2 _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yhup _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YOC X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yo r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Yr1;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YhwB X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkMI;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
clear -Joint.
unfold few_scanned_cap,scan_cost.
revert Joint;generalize(w2n c8) (w2n c24).
intros a b J.
change(10+scan_rate*(1966078+1)+(10+scan_rate*(0+1))+few_tail_cap+28)with(scan_cost 1966078+scan_cost 0+few_tail_cap+28).
apply N.le_trans with(scan_cost b+scan_cost a+few_tail_cap+28).
- unfold scan_cost;generalize(10+scan_rate*(b+1)) (10+scan_rate*(a+1))few_tail_cap;intros.
repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end.
repeat match goal with|-context[operand_steps ?p]=>let n:=eval vm_compute in(operand_steps p)in change(operand_steps p)with n end.
lia.
- unfold scan_cost;pose proof(N.mul_le_mono_l _ _ scan_rate J);unfold scan_rate in*;lia.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End QdVT.
Module IRPreSettled.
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
Import QaY QU QT Qa8 Qn0 QbT Qao QQ QN QbA Qbx Qk9 Qro QnS Qbn QkL QjN Qtn QcQ Qkn QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import Qyr QxK QxO Qo4 Qyn Qj4 Qd1 Qlw QdA QxV Qew Qk7 Ql6 Qyb.
Import list.
Import QcV QoA QeL QdA Qk5 Quz Qe4 Qsx QoT Qmk Qh2 Qyc QrR Qhj Qy2 Qem Qm3 Qeo Quq Qzm Qdo QZ Qgc QkA Qie Qid Qh8 Qh3 Qu6 QbT Qj2 Qet Qc6 QaS Qe3 QJ QY QeQ Qao Qbq Qar QaN Qg2 QaP Qbt Qfs QfG QkT Qpq Qad Qax Qf6 Qlm Qm0 Qag Qcz Qme Qcw Qci Qce QbH Qav Qfd.
Import Classical.
Import Qcg QkT.
Open Scope N_scope.
Import Qad Qbt QBP QAf QAY QzV.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yl5f(x y:panSem.v 64)(w:word 64)pc ls sh:lookup_code Yi(strlit "memcpy")[x;y;ValWord w]=Some(pc,(ls,sh)) ->FLOOKUP ls(strlit "n")=Some(ValWord w).
Proof.
pose proof(eq_refl:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "memcpy"))=option_map(fun d=>fst d)(FLOOKUP Yi(strlit "memcpy")))as D.
assert(Ps:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "memcpy"))=Some[(strlit "dst",One);(strlit "src",One);(strlit "n",One)])by(vm_compute;reflexivity).
clear D;unfold lookup_code;destruct(FLOOKUP Yi(strlit "memcpy"))as[[ps[b r]]|];[|discriminate Ps].
cbn in Ps;injection Ps as ->;destruct(_&&_)%bool;[|discriminate];intros[=_<- _].
change(FLOOKUP(FEMPTY|+ (strlit "dst",x) |+ (strlit "src",y) |+ (strlit "n",ValWord w))(strlit "n")=Some(ValWord w)).
rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yl5g:floor_ok(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Section Settled.
Context {F:Type}(root:prog 64)(start:state 64 F)(C1 C2:N).
Definition settled(p:prog 64)(b:N):=forall(s t:state 64 F)r k,reached root start p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->source_work YA p s=Some k ->k+(C1+C2)*room t<=b+(C1+C2)*room s/\has_heap t.
Variable pq:prog 64 ->option N.
Variable expand:list mlstring.
Hypothesis pq_ok:forall p n,pq p=Some n ->Ybt C1 root start p n.
Variable rows:mlstring ->option N.
Hypothesis rows_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->rows f=Some n ->Ybt C1 root start body n.
Definition Yl5h(p:prog 64):bool:=match taken 60 p with Some(Npos d)=>match pq p with Some n=>n<=?C2*Npos d|None=>false end|_=>false end.
Definition Yl5i(f:mlstring)(args:list(exp 64)):option N:=if bool_decide(f=strlit "memcpy")then match args with[_;_;panLang.Const w]=>if w2n w+32<?dimword 64 then Some(38+96*(w2n w/8+w2n w mod 8))else None|_=>None end else None.
Definition plain_leaf(p:prog 64):option N:=if floor_ok p then pq p else None.
Definition callee(sq:prog 64 ->option N)(f:mlstring)(args:list(exp 64)):option N:=match Yl5i f args with Some n=>Some n|None=>match coded f with Some b=>if existsb(fun g=>bool_decide(g=f))expand then sq b else match rows f with Some n=>if floor_ok b then Some n else None|None=>plain_leaf b end|None=>None end end.
Definition smaller(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Fixpoint squote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>if Yl5h p then Some 0 else match p with|Dec _ _ _ q=>plus(Some(YA p))(squote fuel q) |Seq a b=>plus(Some 1)(plus(squote fuel a)(squote fuel b)) |If _ a b=>match squote fuel a,squote fuel b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf p)(plus(Some(YA p))(plus(callee(squote fuel)f args)(squote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf p|_=>smaller(plain_leaf p)(if Yg8 p then plus(Some(YA p))(callee(squote fuel)f args)else None)end|_=>plain_leaf p end end.
  Lemma Yl5j p n d:Ybt C1 root start p n ->@takes F p d ->settled p(n-C2*d).
Proof.
intros P T s t r k Re M H E S W;destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_).
destruct(T s t r M H E S)as(Y&Z);unfold owed in X;rewrite(YGi r S)in X;split;[|exact Z].
assert(C2*room t+C2*d<=C2*room s)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Y).
rewrite !N.mul_add_distr_r;lia.
Qed.
Lemma Yl5k p n:plain_leaf p=Some n ->settled p n.
Proof. unfold plain_leaf;destruct(floor_ok p)eqn:Fl;[|discriminate];intro Q;pose proof(Yl5j p n 0(pq_ok p n Q)(Yl4C p Fl))as X;rewrite N.mul_0_r,N.sub_0_r in X;exact X. Qed.
Lemma Yl5l f b n ps rt:FLOOKUP Yi f=Some(ps,(b,rt)) ->match rows f with Some n=>if floor_ok b then Some n else None|None=>plain_leaf b end=Some n ->settled b n.
Proof.
intros D Q;destruct(rows f)as[m|]eqn:R;[|exact(Yl5k _ _ Q)];destruct(floor_ok b)eqn:Fl;[|discriminate Q];injection Q as<-.
pose proof(Yl5j b m 0(rows_ok _ _ _ _ _ D Fl R)(Yl4C b Fl))as X;rewrite N.mul_0_r,N.sub_0_r in X;exact X.
Qed.
Lemma Yl5m p:Yl5h p=true ->settled p 0.
Proof.
unfold Yl5h;destruct(taken 60 p)as[[|d]|]eqn:T;try discriminate;destruct(pq p)as[n|]eqn:Q;[|discriminate];intro Le;apply N.leb_le in Le.
pose proof(Yl5j p n(Npos d)(pq_ok p n Q)(Yl4K 60 p _ T))as X;replace(n-C2*Npos d)with 0 in X by lia;exact X.
Qed.
Lemma Yl5n key sh e q n:settled q n ->settled(Dec key sh e q)(YA(Dec key sh e q)+n).
Proof.
intros Q s t r k Re M H E S W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;discriminate S].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;discriminate S].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s)z o j(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H B S J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[lazymatch goal with|-_+_*room ?w<=_=>change(room w)with(room z)end;lia|exact G].
Qed.
Lemma Yl5o p q a b:settled p a ->settled q b ->settled(Seq p q)(1+(a+b)).
Proof.
intros P Q s t r k Re M H E S W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Edge.
destruct(evaluate(p,s))as[o u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W;destruct o as[o|].
- injection E as<- <-;destruct(P s u _ j Edge M H L S J)as(X&Y);injection W as<-;split;[change(1+j+(C1+C2)*room u<=1+(a+b)+(C1+C2)*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(P s u _ j Edge M H L eq_refl J)as(X&Y).
destruct(Q u t r h(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L))(YI _ _ _ _ L M)Y E S Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+(C1+C2)*room t<=1+(a+b)+(C1+C2)*room s);lia|exact Y2].
Qed.
Lemma Yl5p e p q a b:settled p a ->settled q b ->settled(If e p q)(YA(If e p q)+N.max a b).
Proof.
intros P Q s t r k Re M H E S W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;discriminate S].
rewrite<-?YaO in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s t r j Edge M H E S J)as(X&Y);split;[lia|exact Y].
- destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s t r j Edge M H E S J)as(X&Y);split;[lia|exact Y].
Qed.
  Definition returned f args a:=forall(s:state 64 F)body ls rt(z:state 64 F)v j,reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YA body(set_locals ls(dec_clock s))=Some j ->j+(C1+C2)*room z<=a+(C1+C2)*room s/\has_heap z.
Lemma Yl5q f args a:(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->settled body a) ->returned f args a.
Proof.
intros P s body ls rt z v j Re M H(vs&_&L&_)B J;unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl(set_locals ls(dec_clock s))z _ j Re M H B eq_refl J).
Qed.
Lemma Yl5r f args n:Yl5i f args=Some n ->returned f args n.
Proof.
unfold Yl5i;destruct(bool_decide _)eqn:Fe;[apply bool_decide_spec in Fe;subst f|discriminate].
destruct args as[|d[|q[|[] [|]]]];try discriminate;destruct(_<?_)eqn:Cap;[|discriminate];apply N.ltb_lt in Cap;intros[= <-].
intros s body ls rt z v j Re M H En B J;pose proof(Yte s "memcpy" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
assert(Ln:Ya(set_locals ls(dec_clock s))(strlit "n")w).
{ pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP eval]in Args;destruct(eval s d)as[x|];[|discriminate Args];destruct(eval s q)as[y|];[|discriminate Args];injection Args as<-.
exact(Yl5f _ _ _ _ _ _ L). }
assert(J2:j<=38+96*(w2n w/8+w2n w mod 8))by(refine(YaEW(set_locals ls(dec_clock s))(w2n w)j Cap _ J);rewrite n2w_w2n;exact Ln).
destruct(YdS _(set_locals ls(dec_clock s))z _ Yl5g M H B eq_refl)as(R&Hz);change(room(set_locals ls(dec_clock s)))with(room s)in R.
split;[|exact Hz];exact(N.add_le_mono _ _ _ _ J2(N.mul_le_mono_l _ _(C1+C2)R)).
Qed.
Lemma Yl5s key sh f args q a b:returned f args a ->settled q b ->settled(DecCall key sh f args q)(YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s t r k Re M H E S W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as<- <-;discriminate S);cbn beta iota in W.
destruct(P s body ls rt z _ j Edge M H En B J)as(X&Y).
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q entry y o2 h(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))(YI _ _ _ _ B M)Y Qe S Hw)as(X2&Y2);change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+_*room ?w<=_=>change(room w)with(room y)end;lia|exact Y2].
Qed.
Lemma Yl5t kind f args a:returned f args a ->Yg8(panLang.Call kind f args)=true ->match kind with Some(_,Some _)=>False|_=>True end ->settled(panLang.Call kind f args)(YA(panLang.Call kind f args)+a).
Proof.
intros P Pure Kd s t r k Re M H E S W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[| | | |v|eid exn|ev]|];cbn beta iota in W,E;try(injection E as<- <-;discriminate S).
2:destruct kind as[[dst[h|]]|];[contradiction Kd|injection E as<- <-;discriminate S|injection E as<- <-;discriminate S].
destruct(P s body ls rt z v j Edge M H En B J)as(X&Y).
assert(W0:Some(YA(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;discriminate S|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[lazymatch goal with|-_+_*room ?w<=_=>change(room w)with(room z)end;lia|exact Y]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|discriminate S].
destruct Y as(low&Al);destruct kd.
- split;[lazymatch goal with|-_+_*room ?w<=_=>change(room w)with(room z)end;lia|exists low;exact Al].
- assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg8 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkUp low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[room ?u]=>lazymatch u with s=>fail|_=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkUq _ u Au)as Ru end end.
split;[rewrite<-Rz in Ru;pose proof(N.mul_le_mono_l _ _(C1+C2)Ru);lia|eexists;exact Au].
Qed.
Lemma Yl5u sq f args a:(forall p n,sq p=Some n ->settled p n) ->callee sq f args=Some a ->returned f args a.
Proof.
intros IH X;unfold callee in X;destruct(Yl5i f args)as[m|]eqn:Fx;[injection X as<-;exact(Yl5r f args m Fx)|].
apply Yl5q;intros ps body rt D;rewrite(Yl4I _ _ _ _ D)in X;destruct(existsb _ _);[exact(IH _ _ X)|exact(Yl5l _ _ _ _ _ D X)].
Qed.
Lemma Yl5v p a b n:(forall m,a=Some m ->settled p m) ->(forall m,b=Some m ->settled p m) ->smaller a b=Some n ->settled p n.
Proof.
intros A B;destruct a as[x|],b as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma Yl5w fuel p:squote(S fuel)p=if Yl5h p then Some 0 else match p with|Dec _ _ _ q=>plus(Some(YA p))(squote fuel q) |Seq a b=>plus(Some 1)(plus(squote fuel a)(squote fuel b)) |If _ a b=>match squote fuel a,squote fuel b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf p)(plus(Some(YA p))(plus(callee(squote fuel)f args)(squote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf p|_=>smaller(plain_leaf p)(if Yg8 p then plus(Some(YA p))(callee(squote fuel)f args)else None)end|_=>plain_leaf p end.
Proof. reflexivity. Qed.
Theorem Yl5x fuel:forall p n,squote fuel p=Some n ->settled p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|rewrite Yl5w in Q].
destruct(Yl5h p)eqn:Off;[injection Q as<-;exact(Yl5m p Off)|].
pose proof(fun f args a=>Yl5u(squote fuel)f args a IH)as Callee.
destruct p;try exact(Yl5k _ _ Q).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);exact(Yl5n _ _ _ _ _(IH _ _ Q)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->);exact(Yl5o _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct(squote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(squote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(Yl5p _ _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct o as[[dst[h|]]|];[exact(Yl5k _ _ Q)| |].
all:revert Q;apply Yl5v;[intros w0 X;exact(Yl5k _ _ X)|];intros w0 Q;lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end;apply plus_some in Q as(x&y& [= <-] &Q& ->);lazymatch goal with|-settled(panLang.Call ?kd ?f ?args)_=>exact(Yl5t kd f args _(Callee f args _ Q)Pure I)end.
- revert Q;apply Yl5v;[intros w0 X;exact(Yl5k _ _ X)|];intros w0 Q;apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->);lazymatch goal with|-settled(DecCall ?key ?sh ?f ?args ?q)_=>exact(Yl5s key sh f args q _ _(Callee f args _ Qa)(IH q _ Qb))end.
Qed.
End Settled.
End IRPreSettled.
Module Q83.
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
Import QT Qa8 Qao QQ QN Qk9 QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz Qce.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import IRPreSettled.
Import extra.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition calm {F}(s:state 64 F)(p:prog 64)(b:N):=mapped s ->has_heap s ->forall t r k,evaluate(p,s)=(r,t) ->settles r=true ->room s<=room t ->source_work YA p s=Some k ->k<=b.
Section Calm.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Lemma YYv s p a b:a<=b ->calm s p a ->calm s p b.
Proof. intros L H M Hp t r k E S R W;exact(N.le_trans _ _ _(H M Hp t r k E S R W)L). Qed.
Lemma Yl5y s p b:Yda Ytj p=Some b ->calm s p b.
Proof. intros Q M _ t r k E S _ W;exact(YdY _ Ywd _ _ Q s r t k M E ltac:(intros ->;discriminate S)W). Qed.
Lemma Yl5z s p d b:@takes F p d ->0<d ->calm s p b.
Proof. intros T D M H t r k E S R _;destruct(T s t r M H E S)as(X&_);lia. Qed.
Lemma Yl60 s key sh e q n:floor_ok q=true ->(forall v,eval s e=Some v ->shape_of v=sh ->calm(set_var key v s)q n) ->calm s(Dec key sh e q)(YA(Dec key sh e q)+n).
Proof.
intros Fl Q M H t r k E S R W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;discriminate S].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;discriminate S].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl(eq_sym Shp)M H z o j B S R J);lia.
Qed.
Lemma Yl61 s p q a b:floor_ok p=true ->floor_ok q=true ->calm s p a ->(forall u,evaluate(p,s)=(None,u) ->mapped u ->room s<=room u ->calm u q b) ->calm s(Seq p q)(1+(a+b)).
Proof.
intros Fp Fq P Q M H t r k E S R W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W;destruct o as[o|].
- injection E as<- <-;pose proof(P M H u _ j L S R J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(YI _ _ _ _ L M)as Mu.
destruct(YdS p s u None Fp M H L eq_refl)as(Ru&Hu).
destruct(YdS q u t r Fq Mu Hu E(YGi r S))as(Rt&_).
pose proof(P M H u None j L eq_refl ltac:(lia)J).
pose proof(Q u eq_refl Mu ltac:(lia)Mu Hu t r h E S ltac:(lia)Hw).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma Yl62 s e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->calm s p a) ->(eval s e=Some(ValWord(n2w 0)) ->calm s q b) ->calm s(If e p q)(YA(If e p q)+N.max a b).
Proof.
intros P Q M H t r k E S R W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;discriminate S].
rewrite<-?YaO in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w.
destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl M H t r j E S R J);lia.
- destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(intro X;rewrite(proj2(bool_decide_spec _)X)in Z;discriminate Z)M H t r j E S R J);lia.
Qed.
  Definition stays s ls(body:prog 64):=mapped s ->has_heap s ->forall v z,evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z<=room s/\has_heap z.
Lemma stays_floor s ls body:floor_ok body=true ->stays s ls body.
Proof. intros Fb M H v z B;exact(YdS body(set_locals ls(dec_clock s))z _ Fb M H B eq_refl). Qed.
Definition Yl63 s f args a:=forall body ls rt,QJ.entry_call s f args body ls rt ->stays s ls body/\calm(set_locals ls(dec_clock s))body a.
Lemma Yl64 s key sh f args q a b:floor_ok q=true ->Yl63 s f args a -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->room s<=room z ->calm(set_var key v(set_locals(locals s)z))q b) ->calm s(DecCall key sh f args q)(YA(DecCall key sh f args q)+(a+b)).
Proof.
intros Fq P Q M H t r k E S R W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P body ls rt En)as(Fb&Pb).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as<- <-;discriminate S);cbn beta iota in W.
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
pose proof(YI _ _ _ _ B M)as Mz.
destruct(Fb M H _ z B)as(Rz&Hz).
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(YdS q entry y o2 Fq Mz Hz Qe(YGi _ S))as(Ry&_);change(room entry)with(room z)in Ry end.
change(room s<=room y)in R.
pose proof(Pb M H z _ j B eq_refl ltac:(change(room s<=room z);lia)J).
pose proof(Q body ls rt _ z En B Mz ltac:(lia)Mz Hz y o2 h Qe S ltac:(change(room z<=room y);lia)Hw).
injection W as<-;lia.
Qed.
  Lemma Yl65 s f args a:Yl63 s f args a ->calm s(panLang.Call(Some(None,None))f args)(YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros P M H t r k E S R W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P body ls rt En)as(_&Pb).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[| | | |v|eid exn|ev]|];cbn beta iota in W,E;try(injection E as<- <-;discriminate S).
destruct(negb _)in E;[injection E as<- <-;discriminate S|].
injection E as<- <-;change(room s<=room z)in R.
assert(W0:Some(YA(panLang.Call(Some(None,None))f args)+(j+0))=Some k)by exact W.
injection W0 as<-;pose proof(Pb M H z _ j B eq_refl R J);lia.
Qed.
End Calm.
  Theorem Yl66 {F} root(start:state 64 F)C1 C2 p n b:Ybt C1 root start p n ->floor_ok p=true ->n<=C2 -> (forall s,reached root start p s ->calm s p b) ->settled root start C1 C2 p b.
Proof.
intros P Fl Le Q s t r k Re M H E S W.
destruct(YdS p s t r Fl M H E(YGi r S))as(Rt&Ht);split;[|exact Ht].
destruct(N.le_gt_cases(room s)(room t))as[Eq|Lt].
- pose proof(Q s Re M H t r k E S Eq W);assert(room t=room s)as ->by lia;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(YGi r S)in X.
assert(C2*(room t+1)<=C2*room s)by(apply N.mul_le_mono_l;lia);rewrite !N.mul_add_distr_r;lia.
Qed.
Section Special.
Context {F:Type}(root:prog 64)(start:state 64 F)(C1 C2:N).
Variable pq:prog 64 ->option N.
Variable expand:list mlstring.
Hypothesis pq_ok:forall p n,pq p=Some n ->Ybt C1 root start p n.
Variable rows:mlstring ->option N.
Hypothesis rows_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->rows f=Some n ->Ybt C1 root start body n.
Variable special:mlstring ->option N.
Hypothesis special_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->special f=Some n ->settled root start C1 C2 body n.
Definition ccallee(sq:prog 64 ->option N)(f:mlstring)(args:list(exp 64)):option N:=match special f with Some n=>Some n|None=>callee pq expand rows sq f args end.
Fixpoint cquote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>if Yl5h C2 pq p then Some 0 else match p with|Dec _ _ _ q=>plus(Some(YA p))(cquote fuel q) |Seq a b=>plus(Some 1)(plus(cquote fuel a)(cquote fuel b)) |If _ a b=>match cquote fuel a,cquote fuel b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf pq p)(plus(Some(YA p))(plus(ccallee(cquote fuel)f args)(cquote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf pq p|_=>smaller(plain_leaf pq p)(if Yg8 p then plus(Some(YA p))(ccallee(cquote fuel)f args)else None)end|_=>plain_leaf pq p end end.
Lemma Yl67 sq f args a:(forall p n,sq p=Some n ->settled root start C1 C2 p n) ->ccallee sq f args=Some a ->returned root start C1 C2 f args a.
Proof.
intros IH X;unfold ccallee in X;destruct(special f)as[m|]eqn:Sp;[injection X as<-;apply Yl5q;intros ps body rt D;exact(special_ok _ _ _ _ _ D Sp)|].
exact(Yl5u root start C1 C2 pq expand pq_ok rows rows_ok sq f args a IH X).
Qed.
Lemma Yl68 fuel p:cquote(S fuel)p=if Yl5h C2 pq p then Some 0 else match p with|Dec _ _ _ q=>plus(Some(YA p))(cquote fuel q) |Seq a b=>plus(Some 1)(plus(cquote fuel a)(cquote fuel b)) |If _ a b=>match cquote fuel a,cquote fuel b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf pq p)(plus(Some(YA p))(plus(ccallee(cquote fuel)f args)(cquote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf pq p|_=>smaller(plain_leaf pq p)(if Yg8 p then plus(Some(YA p))(ccallee(cquote fuel)f args)else None)end|_=>plain_leaf pq p end.
Proof. reflexivity. Qed.
Theorem Yl69 fuel:forall p n,cquote fuel p=Some n ->settled root start C1 C2 p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|rewrite Yl68 in Q].
destruct(Yl5h C2 pq p)eqn:Off;[injection Q as<-;exact(Yl5m root start C1 C2 pq pq_ok p Off)|].
pose proof(fun f args a=>Yl67(cquote fuel)f args a IH)as Callee.
destruct p;try exact(Yl5k root start C1 C2 pq pq_ok _ _ Q).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);exact(Yl5n root start C1 C2 _ _ _ _ _(IH _ _ Q)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->);exact(Yl5o root start C1 C2 _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct(cquote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(cquote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(Yl5p root start C1 C2 _ _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct o as[[dst[h|]]|];[exact(Yl5k root start C1 C2 pq pq_ok _ _ Q)| |].
all:revert Q;apply(Yl5v root start C1 C2);[intros w0 X;exact(Yl5k root start C1 C2 pq pq_ok _ _ X)|];intros w0 Q;lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end;apply plus_some in Q as(x&y& [= <-] &Q& ->);lazymatch goal with|-settled root start C1 C2(panLang.Call ?kd ?f ?args)_=>exact(Yl5t root start C1 C2 kd f args _(Callee f args _ Q)Pure I)end.
- revert Q;apply(Yl5v root start C1 C2);[intros w0 X;exact(Yl5k root start C1 C2 pq pq_ok _ _ X)|];intros w0 Q;apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->);lazymatch goal with|-settled root start C1 C2(DecCall ?key ?sh ?f ?args ?q)_=>exact(Yl5s root start C1 C2 key sh f args q _ _(Callee f args _ Qa)(IH q _ Qb))end.
Qed.
End Special.
End Q83.
Module QdVU.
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
Import QQ Qao Qay QT QU QN QYQ QbT QdH QaP Qbg QaL Qab Qjj QZ QsX Qa8 Qk9 QeQ QbM Qr7 QaZ Qap Qbe QgI Qa7 Qa2y Qt2 Qiy Qa2w.
Import words alignment.
Import extra.
Import alignment.
Import QG QQ QJ QN QT QU Qby Qbg QaH QaX QaT QaL QZ QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qao Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import list.
Import alist.
Import QcK QcU Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qjj Qww.
Import Qa8 QUk QaZ QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP Qiy.
Import QNI QKL Qas QZ QQf Qat Qby QN QT QJ QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI QYN Qb1F QZ QaL QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QZ QaM Qgk QfF Qat QU Qay Qao Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qjj Qat Qa9 QcU.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw Qa8 QaP Qf0 Qa2 QbT.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qao Qay QaL QZ Qum QbM QiZ Qab QaZ.
Import FrameIterationWork.
Import QJ Qbg Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 QcU Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas QaL Qb5y Q9X Qjj Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 Qao Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QaZ QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA Qbg QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP Qiy.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QcU QEH QaL.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qao Qay QaZ QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh QZ Qab QfW Qfp Ql5 QfY Qa2 QoP Qbp Qao Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 Qao QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qiy.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QaL QiN QZ Qas QG QaT QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY QZ Qh5.
Import QY9 QcqI QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF Qbg.
Import Qc3c QQb.
Import QcU QZ Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QaL QdE7 QdEB QdEC QdEG QdEH QdEA QdEe QdF0 QdFw.
Import QdG0 QdBz Qat.
Import QbT QaP QeQ QU QT QN QQ Qds Qfl Qyl Qao Qay QJ QbM QaT QaL Qat QZ QcJI QcJM QdF0 QcJw QdIe QNJ.
Import SiteTracker QJ QQ QdDo QdG0.
Import QdIg QcJg QcJq QdIf QdK8 QdKM QdKN QdKO QdKP QcU QrN QdKQ QdKR QdKS Qiy Qbg QdKT Q83 Qa2x Qa2y QCe.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Ltac fee:=repeat match goal with|-context[@YA ?q]=>let v:=eval vm_compute in(@YA q)in change(@YA q)with v end;lia.
Ltac by_seq a b:=lazymatch goal with|-calm ?s(Seq ?p ?q)_=>refine(YYv s _ _ _ _(Yl61 s p q a b(eq_refl:Qcg.floor_ok p=true)(eq_refl:Qcg.floor_ok q=true)_ _))end.
Ltac by_dec n:=lazymatch goal with|-calm ?s(Dec ?k ?h ?e ?q)_=>refine(YYv s _ _ _ _(Yl60 s k h e q n(eq_refl:Qcg.floor_ok q=true)_))end.
Ltac by_if a b:=lazymatch goal with|-calm ?s(If ?e ?p ?q)_=>refine(YYv s _ _ _ _(Yl62 s e p q a b _ _))end.
Ltac by_bind a b:=lazymatch goal with|-calm ?s(DecCall ?k ?h ?f ?l ?q)_=>refine(YYv s _ _ _ _(Yl64 s k h f l q a b(eq_refl:Qcg.floor_ok q=true)_ _))end.
Ltac by_drop a:=lazymatch goal with|-calm ?s(panLang.Call(Some(None,None))?f ?l)_=>refine(YYv s _ _ _ _(Yl65 s f l a _))end.
Ltac by_quote:=lazymatch goal with|-calm ?s ?p _=>let q:=eval vm_compute in(Yda Ytj p)in lazymatch q with Some ?n=>refine(YYv s _ n _ _(Yl5y s p n(eq_refl:Yda Ytj p=Some n)));lia end end.
  Definition ripe {F}(s:state 64 F)(tab:word 64)(size:N):Prop:=exists nodes root live tag,Yan s tab 0(n2w size) /\Yan s tab 40 nodes/\Yan s tab 56 root/\ (root<>n2w 0 ->YpQ s nodes(n2w size*n2w 8)%w live tag/\live root).
Lemma YIN {F}(s t:state 64 F)tab size:memory t=memory s ->memaddrs t=memaddrs s ->ripe s tab size ->ripe t tab size.
Proof.
intros M D(nodes&root&live&tag&S0&S40&S56&Tree);exists nodes,root,live,tag.
unfold Yan,YpQ,YkV,YfZ,Yl in*;rewrite M,D;exact(conj S0(conj S40(conj S56 Tree))).
Qed.
Lemma Yl6A {F}(s0:state 64 F)h r size:mapped s0 ->YaT s0 h r ->Yaw r=size ->ripe s0(Qat.Yo r)size.
Proof.
intros M0(Ready&Links)B.
assert(Slot:forall t off a,Yan s0 t off a ->Yan s0 t off a)by(intros t off a X;exact X).
destruct Links as[Empty|(pos&next&live&tag&slots&root&_&Row)].
- destruct Ready as(_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&Head&_)).
pose proof Lay as(_&_&_&_&_&S0&_&_&S40&_&S48);rewrite B in S0.
exists(array_nodes(table_arrays_at r)),(n2w 0),(fun _=>False),(fun _=>n2w 0).
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[|intro Bad;contradiction(Bad eq_refl)]]].
apply Slot;split;[|exact Empty].
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(auto)))as D64;rewrite(proj2 M0)in*;exact(YkbL _ D48 D64).
- pose proof Row as(Lay&_&_&_&_&_& (Index&_) &_).
destruct Index as(_&_&S0&_&S40&_&S56& (Tree&Top&_) &_);rewrite B in S0,Tree.
exists(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[exact(Slot _ _ _ S56)|]]].
intros _;split;[|exact Top].
exact Tree.
Qed.
Definition Yl6B size:N:=YMj(n2w 1:word 64)(size*8).
Lemma Yl6C root size:YMj root(size*8)<=Yl6B size.
Proof. unfold Yl6B,YMj,YaYa;change(bool_decide((n2w 1:word 64)=n2w 0))with false;destruct(bool_decide(root=n2w 0));unfold YaYX;lia. Qed.
Lemma Yl6D {F}(s:state 64 F)tab size:mapped s ->Ya s(strlit "t")tab ->ripe s tab size ->size+32<dimword 64 ->QbT.Ybq s(Yh guestFn_htab_find_leaf)(Yl6B size).
Proof.
intros M T(nodes&root&live&tag&S0&S40&S56&Tree)Fit r t k E Nt W.
refine(N.le_trans _ _ _ _(Yl6C root size)).
refine(YaYc s tab(n2w size)nodes root live tag(size*8)M T _ Tree _ r t k E Nt W).
- intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
Lemma Y5h {F}(s:state 64 F)f args body ls rt vs ps b0 r0:mapped s ->QJ.entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->FLOOKUP Yi f=Some(ps,(b0,r0)) ->body=b0/\ls=FEMPTY|++ZIP(MAP fst ps,vs).
Proof.
intros M(vs' &Args&L&_)A D;rewrite Args in A;injection A as ->;unfold lookup_code in L;rewrite(proj1 M),D in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _;auto.
Qed.
Definition get_tail:prog 64:=match Yh guestFn_htab_get with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma get_is:Yh guestFn_htab_get=DecCall(strlit "leaf")One(strlit "htab_find_leaf")[Var Local(strlit "t");Var Local(strlit "key")]get_tail.
Proof. reflexivity. Qed.
Lemma leaf_decl:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ya5B:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yl6E {F}(s u:state 64 F)g e:evaluate(If g(panLang.Return e)panLang.Skip,s)=(None,u) ->u=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply bool_decide_spec in Z;subst w;injection E as<-;auto.
- destruct(eval s e);[destruct(_<=?_)in E|];discriminate E.
Qed.
Lemma Yl6F {F}(s:state 64 F)size c:YYB size=Some c ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->calm s(Yh guestFn_memeq)c.
Proof. intros C N Fit _ _ t r k _ _ _ W;exact(YaZg s size c k C N Fit W). Qed.
Lemma slot_read {F}(s:state 64 F)tab off w v:Ya s(strlit "t")tab ->Yan s tab off w ->eval s(Ye9 off)=Some v ->v=ValWord w.
Proof. intros T(D&C)E;rewrite(YdB s tab off w T D C)in E;injection E as<-;reflexivity. Qed.
Theorem Yl6G {F}(s:state 64 F)tab size c:Ya s(strlit "t")tab ->ripe s tab size ->size+32<dimword 64 ->YYB size=Some c ->calm s(Yh guestFn_htab_get)(100+Yl6B size+c).
Proof.
intros T R Fit C M H;revert M H;enough(X:mapped s ->calm s(Yh guestFn_htab_get)(100+Yl6B size+c))by exact(fun M=>X M M).
intro M;rewrite get_is.
refine(YYv _ _ _ _ _(Yl64 s(strlit "leaf")One(strlit "htab_find_leaf")[Var Local(strlit "t");Var Local(strlit "key")]get_tail(Yl6B size)(90+c)eq_refl _ _)).
{ change(3+(Yl6B size+(90+c))<=100+Yl6B size+c);lia. }
- intros body ls rt En.
destruct(FLOOKUP(locals s)(strlit "key"))as[key|]eqn:K;[|destruct En as(vs&A&_);cbn[extra.OPT_MMAP eval]in A;rewrite T,K in A;discriminate A].
destruct(Y5h s _ _ body ls rt[ValWord tab;key]_ _ _ M En ltac:(cbn[extra.OPT_MMAP eval];rewrite T,K;reflexivity)leaf_decl)as(-> & ->).
split;[apply stays_floor;vm_compute;reflexivity|].
intros _ _ t r k E S _ W;refine(Yl6D _ tab size _ _ _ Fit r t k E _ W);[exact M|unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact(YIN s _ tab size eq_refl eq_refl R)|intros ->;discriminate S].
- intros body ls rt v z En Run Mz _.
destruct(FLOOKUP(locals s)(strlit "key"))as[key|]eqn:K;[|destruct En as(vs&A&_);cbn[extra.OPT_MMAP eval]in A;rewrite T,K in A;discriminate A].
destruct(Y5h s _ _ body ls rt[ValWord tab;key]_ _ _ M En ltac:(cbn[extra.OPT_MMAP eval];rewrite T,K;reflexivity)leaf_decl)as(-> & ->).
pose proof(fun X=>Yzz _ z _ X Run)as Fr;specialize(Fr(proj1 M)).
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs z=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
set(y:=set_var _ v(set_locals(locals s)z)).
assert(Ry:ripe y tab size)by exact(YIN s y tab size Mem Dom R).
assert(Ty:Ya y(strlit "t")tab)by(unfold Ya,y;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(My:mapped y)by exact Mz.
clearbody y;clear - Ry Ty My Fit C.
destruct Ry as(nodes&root&live&tag&S0&_).
unfold get_tail,Yh,guestFn_htab_get;cbn[panLang.body].
by_seq 10(79+c);[lia|by_quote|].
intros u Eu Mu _.
destruct(Yl6E _ _ _ _ Eu)as(-> &_).
by_dec(74+c);[fee|].
intros v1 E1 _;pose proof(slot_read y tab 0(n2w size)v1 Ty S0 E1)as ->.
by_dec(69+c);[fee|].
intros v2 _ _.
by_dec(64+c);[fee|].
intros v3 _ _.
by_bind c 40;[fee| |].
+intros body ls rt(vs&A&L&_).
lazymatch goal with|-_/\calm(set_locals _(dec_clock ?w))_ _=>set(x:=w)in*end.
assert(Kx:FLOOKUP(locals x)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);try congruence);reflexivity).
assert(Cx:panSem.code x=Yi)by exact(proj1 My).
clearbody x;cbn[extra.OPT_MMAP]in A.
change(eval x(Var Local(strlit "klen")))with(FLOOKUP(locals x)(strlit "klen"))in A;rewrite Kx in A.
lazymatch type of A with context[OPTION_BIND(eval x ?e)]=>destruct(eval x e)as[v5|];[|discriminate A]end;cbn[OPTION_BIND]in A;lazymatch type of A with context[OPTION_BIND(eval x ?e)]=>destruct(eval x e)as[v6|];[|discriminate A]end;cbn in A.
lazymatch type of A with Some ?q=Some _=>assert(vs=q)as ->by congruence end;unfold lookup_code in L;rewrite Cx,Ya5B in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(Yl6F _ size c C _ Fit);unfold Ya;cbn[set_locals locals].
change(FLOOKUP(FEMPTY|+ (strlit "a",v5) |+ (strlit "b",v6) |+ (strlit "n",ValWord(n2w size)))(strlit "n")=Some(ValWord(n2w size))).
rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros ? ? ? ? ? _ _ _ _;by_quote.
Qed.
Lemma Yl6H {F}(s:state 64 F)heap acc owns vals:mapped s ->YTJ s heap acc owns vals ->ripe s acc 20.
Proof.
intros M[(ks&ns&ord&half&Lay&Head&Empty&_)|((ks&ns&ord&half&pos&next&_& (Fresh&root&live&tag& (Ix&_) &_) &_) &_)].
- pose proof Lay as(_&_&_&_&_&S0&_&_&S40&_&S48).
assert(S56:Yan s acc 56(n2w 0)).
{ split;[|exact Empty];pose proof(proj1 S48)as D48;pose proof(proj1(Head 64(n2w 1)ltac:(auto)))as D64;rewrite(proj2 M)in*;exact(YkbL _ D48 D64). }
exists ns,(n2w 0),(fun _=>False),(fun _=>n2w 0);split;[exact S0|split;[exact S40|split;[exact S56|intro Bad;contradiction(Bad eq_refl)]]].
- pose proof(proj1 Fresh)as Lay.
destruct Lay as(_&_&_&_&_&S0&_&_&S40&_).
destruct Ix as(_&_&_&_&_&_&S56& (Tree&Top&_) &_).
exists ns,root,live,tag;split;[exact S0|split;[exact S40|split;[exact S56|intros _;split;[exact Tree|exact Top]]]].
Qed.
Lemma Yl6I {F}(s:state 64 F)tab size p:Ya s(strlit "t")tab ->ripe s tab size ->size+32<dimword 64 ->YaZu(Yl6B size)size=Some p ->mapped s ->calm s(Yh guestFn_htab_del)p.
Proof.
intros T R Fit P M _ _ t r k E S _ W.
refine(YaZv s tab size(Yl6B size)p r t k _ _ T _ Fit _ P E ltac:(intros ->;discriminate S)W).
- unfold YaZl;rewrite(proj1 M);exact Ya5B.
- unfold YaZr;rewrite(proj1 M);exact leaf_decl.
- destruct R as(nodes&root&live&tag& (D&C) &_);exact(YdB s tab 0(n2w size)T D C).
- intros ls entry Te r1 u h E1 N1 W1;exact(Yl6D entry tab size M Te(YIN s entry tab size eq_refl eq_refl R)Fit r1 u h E1 N1 W1).
Qed.
Definition get32:N:=Eval vm_compute in match YYB 32 with Some c=>100+Yl6B 32+c|None=>0 end.
Definition get20:N:=Eval vm_compute in match YYB 20 with Some c=>100+Yl6B 20+c|None=>0 end.
Definition get60:N:=Eval vm_compute in match YYB 60 with Some c=>100+Yl6B 60+c|None=>0 end.
Definition del32:N:=Eval vm_compute in match YaZu(Yl6B 32)32 with Some c=>c|None=>0 end.
Eval vm_compute in(get20,get32,get60,del32).
Lemma quick32 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 32 ->calm s(Yh guestFn_htab_get)get32.
Proof. intros T R;destruct(YYB 32)as[c|]eqn:C;[|vm_compute in C;discriminate C];pose proof(Yl6G s tab 32 c T R eq_refl C)as X;vm_compute in C;injection C as<-;exact X. Qed.
Lemma quick20 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 20 ->calm s(Yh guestFn_htab_get)get20.
Proof. intros T R;destruct(YYB 20)as[c|]eqn:C;[|vm_compute in C;discriminate C];pose proof(Yl6G s tab 20 c T R eq_refl C)as X;vm_compute in C;injection C as<-;exact X. Qed.
Lemma quick60 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 60 ->calm s(Yh guestFn_htab_get)get60.
Proof. intros T R;destruct(YYB 60)as[c|]eqn:C;[|vm_compute in C;discriminate C];pose proof(Yl6G s tab 60 c T R eq_refl C)as X;vm_compute in C;injection C as<-;exact X. Qed.
Lemma drop32 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 32 ->mapped s ->calm s(Yh guestFn_htab_del)del32.
Proof. intros T R M;refine(Yl6I s tab 32 del32 T R eq_refl _ M);vm_compute;reflexivity. Qed.
End QdVU.
Module QdVV.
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
Import QN QT QU Qda Qix Qbe Q2j Qf0 QaZ QTP Q1d QaN Qab QsX Q5M QZ QaQ Qgw QQ Qad Qax QarK.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qk5 Qsx QoT Qhj Qem QZ QJ QeQ Qao QaN Qg2 QaP Qbt Qad Qax Qm0 Qcz.
Import Classical.
Import Qcg Qad Qbt QAf QAY QzV.
Import List.
Import Base.
Import Qay QbM QaP Qao QQ.
Import Q1d Q2j IRPreSettled Q83 QdVU.
Import QaHe QaHg Q5M QarK QaN Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Lemma Yl6J {F}(inv:state 64 F ->N ->Prop)(g:exp 64)(b:prog 64)(p:N):floor_ok b=true -> (forall s m w,inv s m ->mapped s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->calm(dec_clock s)b p/\ forall u r,evaluate(b,dec_clock s)=(r,u) ->Ykh r=true ->exists m',m'<m/\inv u m') ->forall m s,inv s m ->calm s(While g b)(YA(While g b)+(YA(While g b)+p)*(m+1)).
Proof.
intros Fb Step;induction m as[m IH]using(well_founded_induction N.lt_wf_0).
intros s I M H t r k E S R W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
destruct(Step s m v I M G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence))as(Pay&Next).
destruct(Yaz YA b(dec_clock s))as[j J].
rewrite<-YaO,J in W.
pose proof(YI _ _ _ _ B M)as Mu.
set(c:=YA(While g b))in*.
assert(Close:settles res=true ->room s<=room u ->j<=p)by(intros A Rb;exact(Pay M H u res j B A Rb J)).
assert(Floor:settles res=true ->room u<=room s/\has_heap u)by(intro A;exact(YdS b(dec_clock s)u res Fb M H B(YGi res A))).
assert(Go:Ykh res=true ->evaluate(While g b,u)=(r,t) ->match source_work YA(While g b)u with Some h=>Some(c+(j+h))|None=>None end=Some k ->k<=c+(c+p)*(m+1)).
{ intros Rep E2 W2;destruct(Next u res B Rep)as(m' &Lt&Iu).
assert(Sr:settles res=true)by(destruct res as[[]|];try discriminate Rep;reflexivity).
destruct(Floor Sr)as(Ru&Hu);destruct(Yaz YA(While g b)u)as[h Hh];rewrite Hh in W2;injection W2 as<-.
assert(Fw:floor_ok(While g b)=true)by exact Fb.
destruct(YdS _ u t r Fw Mu Hu E2(YGi r S))as(Rt&_).
pose proof(Close Sr ltac:(lia));pose proof(IH m' Lt u Iu Mu Hu t r h E2 S ltac:(lia)Hh).
assert((c+p)*(m'+1)<=(c+p)*m)by(apply N.mul_le_mono_l;lia);lia. }
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try(injection E as<- <-;try discriminate S;injection W as<-;pose proof(Close eq_refl R);nia).
all:refine(Go eq_refl E _);destruct(source_work YA(While g b)u);exact W.
Qed.
Definition Yl6K(m:N):N:=38+96*(m/8+m mod 8).
Lemma Yl6L {F}(s:state 64 F)d q e size:mapped s ->eval s e=Some(ValWord(n2w size)) ->size+32<dimword 64 ->Yl63 s(strlit "memcpy")[d;q;e](Yl6K size).
Proof.
intros M V Fit body ls rt En;pose proof(Yte s "memcpy" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Ln:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w size)).
{ pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in Args;destruct(eval s d)as[x|];[|discriminate Args];destruct(eval s q)as[y|];[|discriminate Args];rewrite V in Args;injection Args as<-.
exact(Yl5f _ _ _ _ _ _ L). }
intros _ _ t r k _ _ _ W;exact(YaEW(set_locals ls(dec_clock s))size k Fit Ln W).
Qed.
Lemma Yl6M a b:a<=b ->Yl6K a<=Yl6K(8*(b/8)+7).
Proof.
intro L;unfold Yl6K.
pose proof(N.div_le_mono a b 8 ltac:(lia)L).
assert((8*(b/8)+7)/8=b/8)as ->by(rewrite N.mul_comm,N.div_add_l by lia;change(7/8)with 0;lia).
assert((8*(b/8)+7)mod 8=7)as ->by(rewrite N.add_comm,N.mul_comm,N.Div0.mod_add;reflexivity).
pose proof(N.mod_lt a 8 ltac:(lia));nia.
Qed.
  Definition listed {F}(s:state 64 F)(l:word 64)(n:N):Prop:=exists data cap,YeR s l data n cap/\n<=cap/\w2n l+24<=w2n data/\w2n data+cap*40<=w2n Yy.
Definition list_top:N:=6291456.
Lemma Yl6N {F}(s:state 64 F)l off v:mapped s ->Ya s(strlit "l")l ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w off)]))=Some v ->ordinaryDomain(l+n2w off)%w/\v=match Yl s l off with w=>Val w end.
Proof.
intros M L E;cbn[eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;rewrite ?(proj1 WORD_ADD_0)in E.
destruct(classical_dec _)as[D|]in E;[|discriminate E];injection E as<-.
rewrite(proj2 M)in D;split;[exact D|reflexivity].
Qed.
Lemma Yl6O {F}(s:state 64 F)l n off v:mapped s ->Ya s(strlit "l")l ->listed s l n ->off<=16 ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w off)]))=Some v ->n<=list_top.
Proof.
intros M L(data&cap&_&Le&Lo&Hi)Off E;destruct(Yl6N s l off v M L E)as(D&_).
pose proof(proj1(YkLE _ D))as B.
change(w2n Yy)with 2952790016 in Hi.
assert(w2n(l+n2w off)%w=w2n l+off)as Eq.
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite(N.mod_small off)by lia;apply N.mod_small;lia. }
rewrite Eq in B;unfold list_top;lia.
Qed.
Lemma less_self {F}(s:state 64 F)x y a w:Ya s x a ->Ya s y a ->eval s(Cmp Less(Var Local x)(Var Local y))=Some(ValWord w) ->w=n2w 0.
Proof.
intros X Y E;cbn[eval]in E;unfold Ya in X,Y;rewrite X,Y in E.
cbn[ValWord word_cmp]in E;rewrite word_lt_Zs,Z.ltb_irrefl in E;injection E as<-;reflexivity.
Qed.
Definition walk_inv {F}(n:N)(l:word 64)(s:state 64 F)(m:N):Prop:=exists i,m+i=n/\Ya s(strlit "i")(n2w i) /\Ya s(strlit "n")(n2w n) /\Ya s(strlit "esz")(n2w 40).
Definition step_fee:N:=700.
Lemma Yl6P {F}(s:state 64 F):mapped s ->Ya s(strlit "esz")(n2w 40) ->calm s YLs step_fee.
Proof.
intros M E;unfold YLs.
by_seq 680 15;[unfold step_fee;lia| |intros;by_quote].
by_if 660 5;[fee|intros _ _ _|intros _;by_quote].
unfold Ye07;by_seq 630 25;[lia| |intros;by_quote].
unfold Ye05,copy_call;by_if 560 5;[fee|intros _ _ _|intros _;by_quote].
by_drop(Yl6K 40);[change(Yl6K 40)with 518;fee|].
exact(Yl6L s _ _(loc "esz")40 M E eq_refl).
Qed.
Definition remove_fee(n:N):N:=60+(20+step_fee)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee list_top).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0)))))))(remove_fee list_top)).
by_dec(50+(20+step_fee)*(list_top+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(40+(20+step_fee)*(list_top+1));[fee|intros v2 _ _].
by_dec(30+(20+step_fee)*(list_top+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(20+(20+step_fee)*(list_top+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YYv _ _ _ _ _(Yl6J(walk_inv n l)remove_guard YLs step_fee eq_refl _ n y I)).
{ transitivity(20+(20+step_fee)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl6P(dec_clock u)Mu Eh)|].
intros z r Run Rep;pose proof(Ye0C(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
Lemma YXm {F}(s t:state 64 F)l n:memory t=memory s ->listed s l n ->listed t l n.
Proof. intros M(data&cap&V&R);exists data,cap;split;[unfold YeR,Yl in*;rewrite M;exact V|exact R]. Qed.
Definition Yl6Q:N:=Yc3O.
Print Yc3O.
Lemma Yl6R {F}(s:state 64 F)x:mapped s ->Yl63 s(strlit "alloc")[x]Yl6Q.
Proof.
intros M body ls rt En;pose proof(Yte s "alloc" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split;[intros M0 H0 v z B|intros M2 _ t r k E S _ W].
{ assert(X:exists w,Ya(set_locals ls(dec_clock s))(strlit "n")w).
{ destruct En as(vs&_&L&_);rewrite(proj1 M)in L;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w& -> &Lw);exists w;exact(proj1 Lw). }
destruct X as(w&X);destruct(YTL(set_locals ls(dec_clock s))z w v M0 H0 X B)as(Y&Z);change(room(set_locals ls(dec_clock s)))with(room s)in Y;split;[lia|exact Z]. }
assert(D:exists ps rt0,FLOOKUP Yi(strlit "alloc")=Some(ps,(Yh guestFn_alloc,rt0)))by(eexists;eexists;vm_compute;reflexivity).
destruct D as(ps&rt0&D).
exact(Yamq _(@Yc33 F)_ _ _ _ _ D header_alloc_price _ r t k M2 E ltac:(intros ->;discriminate S)W).
Qed.
Definition grow_fee:N:=Yl6K(8*(40*list_top/8)+7).
Definition push_fee:N:=39300+grow_fee.
Lemma push_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_push)push_fee.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold push_fee.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 _ _].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny&Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
by_bind Yl6Q(220+grow_fee);[unfold Yl6Q,Yc3O;fee|exact(Yl6R y _ My)|].
intros body ls rt v3 z _ _ Mz _.
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with|-Yl63 ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(40*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(Yl6L w _ _ _(40*n)Mz G ltac:(unfold list_top in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl&Ca)end.
split;[exact Fl|refine(YYv _ _ _ _ _ Ca);unfold grow_fee;apply Yl6M,N.mul_le_mono_l;exact Short].
Qed.
Definition upsert_fee:N:=100+(60*(list_top+1)+push_fee).
Lemma upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YwP Y86))))upsert_fee);unfold upsert_fee.
by_dec(90+(60*(list_top+1)+push_fee));[fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(80+(60*(list_top+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YEN _ l 0 data v2 L1 D0 V2)as ->.
by_dec(70+(60*(list_top+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YXm s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(10+60*(list_top+1))(40+push_fee);[lia| |].
- unfold YwP;refine(YYv _ _ _ _ _(Yl6J(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard Ye0J 50 eq_refl _ n y(conj I Py))).
{ transitivity(10+60*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
intros z r Run Rep;pose proof(Ye0K(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YFJ YwP eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YXm y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Y86;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(Yte q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YXm q _ l n eq_refl Lq2)).
Qed.
Eval vm_compute in(remove_fee list_top,push_fee,upsert_fee).
Print Assumptions upsert_calm.
End QdVV.
Module QdVW.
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
Import QN QT QU Qbe Q2j Qf0 QTP Q1d Qab QaQ QQ.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP Qao QQ.
Import Q1d Q2j IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV.
Lemma charged_once {F}(inv:state 64 F ->N ->Prop)(g:exp 64)(b:prog 64)(p q:N):floor_ok b=true -> (forall s m w,inv s m ->mapped s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->calm(dec_clock s)b p/\ (forall u r j,evaluate(b,dec_clock s)=(r,u) ->Ykh r=true ->source_work YA b(dec_clock s)=Some j ->j<=q) /\ forall u r,evaluate(b,dec_clock s)=(r,u) ->Ykh r=true ->exists m',m'<m/\inv u m') ->forall m s,inv s m ->calm s(While g b)(p+YA(While g b)+(YA(While g b)+q)*(m+1)).
Proof.
intros Fb Step;induction m as[m IH]using(well_founded_induction N.lt_wf_0).
intros s I M H t r k E S R W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
destruct(Step s m v I M G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence))as(Pay&Cheap&Next).
destruct(Yaz YA b(dec_clock s))as[j J].
rewrite<-YaO,J in W.
pose proof(YI _ _ _ _ B M)as Mu.
set(c:=YA(While g b))in*.
assert(Close:settles res=true ->room s<=room u ->j<=p)by(intros A Rb;exact(Pay M H u res j B A Rb J)).
assert(Floor:settles res=true ->room u<=room s/\has_heap u)by(intro A;exact(YdS b(dec_clock s)u res Fb M H B(YGi res A))).
assert(Go:Ykh res=true ->evaluate(While g b,u)=(r,t) ->match source_work YA(While g b)u with Some h=>Some(c+(j+h))|None=>None end=Some k ->k<=p+c+(c+q)*(m+1)).
{ intros Rep E2 W2;destruct(Next u res B Rep)as(m' &Lt&Iu).
assert(Sr:settles res=true)by(destruct res as[[]|];try discriminate Rep;reflexivity).
destruct(Floor Sr)as(Ru&Hu);destruct(Yaz YA(While g b)u)as[h Hh];rewrite Hh in W2;injection W2 as<-.
assert(Fw:floor_ok(While g b)=true)by exact Fb.
destruct(YdS _ u t r Fw Mu Hu E2(YGi r S))as(Rt&_).
pose proof(Cheap u res j B Rep J);pose proof(IH m' Lt u Iu Mu Hu t r h E2 S ltac:(lia)Hh).
assert((c+q)*(m'+1)<=(c+q)*m)by(apply N.mul_le_mono_l;lia);lia. }
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try(injection E as<- <-;try discriminate S;injection W as<-;pose proof(Close eq_refl R);nia).
all:refine(Go eq_refl E _);destruct(source_work YA(While g b)u);exact W.
Qed.
Lemma skip_fee {F}(s t:state 64 F)r j:evaluate(YLs,s)=(r,t) ->Ykh r=true ->source_work YA YLs s=Some j ->j<=15.
Proof.
intros E Rep W;unfold YLs in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Ye0A)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(Ye07,s))as[[res|]u]eqn:R in E;[|contradiction(Ye0B _ _ _ R)].
injection E as<- <-;pose proof(Ye0B _ _ _ R)as X;destruct res;try discriminate Rep;contradiction.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition remove_fee(n:N):N:=step_fee+60+(4+15)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee list_top).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0)))))))(remove_fee list_top)).
by_dec(step_fee+50+(4+15)*(list_top+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(step_fee+40+(4+15)*(list_top+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(4+15)*(list_top+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(4+15)*(list_top+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YYv _ _ _ _ _(charged_once(walk_inv n l)remove_guard YLs step_fee 15 eq_refl _ n y I)).
{ transitivity(step_fee+20+(4+15)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl6P(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(Ye0C(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End QdVW.
Module QdVX.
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
Import QN QT QU Qda Qbe Q2j Qf0 QTP Q1d QaN Qab QsX Q5M QaQ QQ Qad Qax QarK.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao QaN Qg2 QaP Qbt Qad Qax Qm0 Qcz.
Import Classical.
Import Qcg Qad Qbt QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP Qao QQ.
Import Q1d Q2j IRPreSettled Q83 QdVU.
Import QaHg Q5M QarK QaN Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV.
Lemma with_heap_calm {F}(s:state 64 F)p b:(has_heap s->calm s p b)->calm s p b.
Proof. intros A M H;exact(A H M H). Qed.
Definition grow_fee:N:=Yl6K 0.
Definition push_fee:N:=39300+grow_fee.
Lemma push_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_push)push_fee.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold push_fee.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&Cp) &NC&Lo&Hi).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 V2 _].
pose proof(YEN(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny&Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
apply with_heap_calm;intro Hy.
by_bind Yl6Q(220+grow_fee);[unfold Yl6Q,Yc3O;fee|exact(Yl6R y _ My)|].
intros body ls rt v3 z En Run Mz Same.
assert(Z:n=0).
{ destruct En as(vs&A&Lk&_);rewrite(proj1 My)in Lk.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lk)as(w& -> &Hw& ->).
destruct(YTL(set_locals ls(dec_clock y))z w v3 My Hy Hw Run)as(Drop&_).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Cy,Ey;rewrite Cy,Ey in A;cbn in A.
rewrite !word_mul_n2w in A;injection A as<-.
change(room z+w2n(n2w(40*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia;nia. }
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with|-Yl63 ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(40*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(Yl6L w _ _ _(40*n)Mz G ltac:(unfold list_top in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl&Ca)end.
split;[exact Fl|refine(YYv _ _ _ _ _ Ca);rewrite Z;apply N.le_refl].
Qed.
Import QdVW.
Lemma upsert_skip_fee {F}(s:state 64 F)data i width:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->forall t r j,evaluate(Ye0J,s)=(r,t) ->Ykh r=true ->source_work YA Ye0J s=Some j ->j<=15.
Proof.
intros Id P Width t r j E Rep W;unfold Ye0J in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Ye0A)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- unfold Ye0I in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body Ye04 loc eval extra.OPT_MMAP]in E;rewrite P,Id,Width in E.
injection E as<- <-;discriminate Rep.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition upsert_fee:N:=150+(19*(list_top+1)+push_fee).
Lemma upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YwP Y86))))upsert_fee);unfold upsert_fee.
by_dec(140+(19*(list_top+1)+push_fee));[fee|].
intros v V _;pose proof(Yl6O s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
by_dec(130+(19*(list_top+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YEN _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(19*(list_top+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YXm s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+19*(list_top+1))(40+push_fee);[lia| |].
- unfold YwP;refine(YYv _ _ _ _ _(charged_once(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard Ye0J 50 15 eq_refl _ n y(conj I Py))).
{ transitivity(60+19*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i 40 Ih Ph Eh)|].
intros z r Run Rep;pose proof(Ye0K(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YFJ YwP eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YXm y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Y86;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(Yte q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YXm q _ l n eq_refl Lq2)).
Qed.
End QdVX.
Module QdVY.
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
Import QN QT Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import Q2p.
Import QN QT Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QaxO.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2p QbNw Qca SiteTracker QaxO Qjy.
Local Opaque evaluate Yi.
  Ltac not_delete E:=exfalso;apply(f_equal Yfwd)in E;vm_compute in E;discriminate E.
Ltac no_delete_inside L:=exfalso;pose proof(Qca.lreach_sub _ _ _ _ L)as Sub;vm_compute in Sub;repeat(destruct Sub as[Sub|Sub];[apply(f_equal Yfwd)in Sub;vm_compute in Sub;discriminate Sub|]);exact Sub.
Definition lookup_mark(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "sl")&&bool_decide(f=strlit "htab_get")|_=>false end.
Example lookup_same:YeCM true=YeIK.
Proof. vm_compute;reflexivity. Qed.
Ltac not_lookup E:=exfalso;rewrite ?lookup_same in E;apply(f_equal lookup_mark)in E;vm_compute in E;discriminate E.
Ltac no_lookup_inside L:=exfalso;pose proof(Qca.lreach_sub _ _ _ _ L)as Sub;rewrite ?lookup_same in Sub;vm_compute in Sub;repeat(destruct Sub as[Sub|Sub];[apply(f_equal lookup_mark)in Sub;vm_compute in Sub;discriminate Sub|]);exact Sub.
Section DeleteSite.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
End DeleteSite.
End QdVY.
Module QdVZ.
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
Import QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import extra.
Import alignment.
Import QG QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import list.
Import alist.
Import QcK Qks Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QcQM Q5F QcQk QcQN QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import QcXW.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QG QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import SiteTracker QJ QQ QdDo.
Import QcJg QcJq QdIf QdKM QrN QdKQ QdKS Q83 Qcz.
Import Parameters.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0 Q1d.
Import Qat Qa9 QHH QG.
Import QN QT QU QQ Qab QgM QJ QaQ QZ7 QWO Qks.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker QR8 QaxO Qvg QFU Qjy QVI.
Import QdVY Qcz Qcg Q83 QdVU QdVV QdVW.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Lemma table_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Section Get.
Context {F:Type}.
Implicit Types s z x:state 64 F.
Lemma get_entry s args tab key body ls rt:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->body=Yh guestFn_htab_get/\Ya(set_locals ls(dec_clock s))(strlit "t")tab/\FLOOKUP ls(strlit "key")=Some key.
Proof.
intros M A En;destruct(Y5h s _ _ body ls rt[ValWord tab;key]_ _ _ M En A table_get_decl)as(-> & ->).
split;[reflexivity|split;reflexivity].
Qed.
Lemma get_calm s args tab key size price:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->ripe s tab size -> (forall x,Ya x(strlit "t")tab ->ripe x tab size ->calm x(Yh guestFn_htab_get)price) ->Yl63 s(strlit "htab_get")args price.
Proof.
intros M A R Q body ls rt En;destruct(get_entry s args tab key body ls rt M A En)as(-> &T&_).
split;[apply stays_floor;vm_compute;reflexivity|exact(Q _ T(YIN s _ tab size eq_refl eq_refl R))].
Qed.
Lemma get_result s args tab key owns body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YmE s tab owns ->Yj z=Yj s/\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->owns p).
Proof.
intros M A En B O;destruct(get_entry s args tab _ body ls rt M A En)as(-> &T&K).
split;[exact(Ysl(set_locals ls(dec_clock s))z v(proj1 M)B)|].
destruct(YHP _ _ _ B)as[Miss|(st&w&_&_&Hit)];[left;exact Miss|right;exists w;split;[exact Hit|intros p ->]].
rewrite Hit in B;exact(YJ0(set_locals ls(dec_clock s))z tab key p owns(proj1 M)T K O B).
Qed.
End Get.
Lemma formed_listed {F}(s:state 64 F)out l data used slots:YLA s out l data used slots 40 ->listed s l used.
Proof. intros(V&Le&_&_&Lo&_& (_&Hi));exists data,slots;split;[exact V|split;[exact Le|split;[exact Lo|exact Hi]]]. Qed.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee:N:=300+(get20+(get32+(remove_fee list_top+del32))).
Theorem remove_quick(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee list_top+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yj s1=Yj s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee list_top+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee list_top+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold YeIK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee list_top+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee list_top+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee list_top)(130+del32);[lia| |].
- unfold YeIJ;by_drop(remove_fee list_top);[fee|].
intros body3 ls3 rt3 En3;pose proof(Yte s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeIJ in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 s3);[reflexivity|exact I3]).
pose proof(YeLg X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yo r)32)by exact(YIN z3 w2 _ _ eq_refl eq_refl(Yl6A z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yo r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yo r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeII.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(Yte w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yo r)_(YIN w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Eval vm_compute in remove_body_fee.
End QdVZ.
Module QdVa.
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
Import QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import extra.
Import alignment.
Import QG QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import list.
Import alist.
Import QcK Qks Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QcQM Q5F QcQk QcQN QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import QcXW.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QG QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import SiteTracker QJ QQ QdDo.
Import QcJg QcJq QdIf QdKM QrN QdKQ QdKS Q83 Qcz.
Import Parameters.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0 Q1d.
Import Qat Qa9 QHH QG.
Import QN QT QU QQ Qab QgM QJ QaQ QZ7 QWO Qks.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker QR8 QaxO Qvg QFU Qjy QVI.
Import QdVY Qcz Qcg Q83 QdVU QdVV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Lemma table_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Section Get.
Context {F:Type}.
Implicit Types s z x:state 64 F.
Lemma get_entry s args tab key body ls rt:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->body=Yh guestFn_htab_get/\Ya(set_locals ls(dec_clock s))(strlit "t")tab/\FLOOKUP ls(strlit "key")=Some key.
Proof.
intros M A En;destruct(Y5h s _ _ body ls rt[ValWord tab;key]_ _ _ M En A table_get_decl)as(-> & ->).
split;[reflexivity|split;reflexivity].
Qed.
Lemma get_calm s args tab key size price:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->ripe s tab size -> (forall x,Ya x(strlit "t")tab ->ripe x tab size ->calm x(Yh guestFn_htab_get)price) ->Yl63 s(strlit "htab_get")args price.
Proof.
intros M A R Q body ls rt En;destruct(get_entry s args tab key body ls rt M A En)as(-> &T&_).
split;[apply stays_floor;vm_compute;reflexivity|exact(Q _ T(YIN s _ tab size eq_refl eq_refl R))].
Qed.
Lemma get_result s args tab key owns body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YmE s tab owns ->Yj z=Yj s/\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->owns p).
Proof.
intros M A En B O;destruct(get_entry s args tab _ body ls rt M A En)as(-> &T&K).
split;[exact(Ysl(set_locals ls(dec_clock s))z v(proj1 M)B)|].
destruct(YHP _ _ _ B)as[Miss|(st&w&_&_&Hit)];[left;exact Miss|right;exists w;split;[exact Hit|intros p ->]].
rewrite Hit in B;exact(YJ0(set_locals ls(dec_clock s))z tab key p owns(proj1 M)T K O B).
Qed.
End Get.
Lemma formed_listed {F}(s:state 64 F)out l data used slots:YLA s out l data used slots 40 ->listed s l used.
Proof. intros(V&Le&_&_&Lo&_& (_&Hi));exists data,slots;split;[exact V|split;[exact Le|split;[exact Lo|exact Hi]]]. Qed.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee:N:=300+(get20+(get32+(remove_fee list_top+del32))).
Theorem remove_quick(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee list_top+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yj s1=Yj s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee list_top+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee list_top+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold YeIK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee list_top+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee list_top+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee list_top)(130+del32);[lia| |].
- unfold YeIJ;by_drop(remove_fee list_top);[fee|].
intros body3 ls3 rt3 En3;pose proof(Yte s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeIJ in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 s3);[reflexivity|exact I3]).
pose proof(YeLg X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yo r)32)by exact(YIN z3 w2 _ _ eq_refl eq_refl(Yl6A z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yo r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yo r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeII.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(Yte w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yo r)_(YIN w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Eval vm_compute in remove_body_fee.
Print Assumptions remove_quick.
End QdVa.
Module QdVb.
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
Import QN QT QU Qbe Qf0 QaQ QQ Qax QJ Q3o Qev Qef QHT Qab Qau QaM.
Import words alignment.
Import Qat Qau Qa9.
Import Q3o QaQ ProtectedGlobal.
Import QQ Qao Qay QT QU QN QdH QaP QaL Qax Qab Qa8 Qk9 QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import alignment.
Import QQ QJ QN QT QU Qby QaH QaX QaT QaL Qax QhI QbY Qab Qat QfS Qa9 Qau QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qao Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import Qa8 QUk QgV.
Import ffi.
Import Qbt Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qau Qat Qby QN QT QJ QU QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QU QaX.
Import QNI Qb1F QaL QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qao Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Qev Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw Qa8 QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qbt QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qax QU Qap QN QQ Qao Qay QaL Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 Q8e QRk Q3y QbRq QfY Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a Qb5 QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu QyS Qas QaL Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qax Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qao Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Ql3 Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH Qau QaL.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qax Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qbt QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qao Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab QfW Qfp Ql5 QfY Qa2 QoP Qbp Qao Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qoz QgQ Qay Qbu Qa2 Qao QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QHT QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qax QhI QfS Qbe QlT QCf QlO Qb5 Qbt QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat Qau QaL QiN Qas QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn Qev QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI Qax QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF.
Import Qc3c QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qb5 Qqh QJ Qab QQ QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN Qau ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QaL QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qao Qay QJ QbM QaT QaL Qat Qax QcJI QcJM QdF0 QcJw QNJ.
Import SiteTracker QdDo.
Import QcJg QcJq QdIf QdKM QrN QdKQ QdKS QdKT QU QT Qa8 QN Qk9.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 Qax Qbt QAf Qay QbM QaP Qao.
Import IRPreSettled.
Import Qm0 Qau QaT.
Import Q0l QSw QaL Qa9 Qat Qb5 QQ QVI Q3o QHT Qb6I Qcz Qcg QzV Q83 QdVU QdVV QdVa.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Eval vm_compute in(floor_ok(Yh guestFn_get_pre_tx_storage),Yda Ytj(Yh guestFn_st_le32),floor_ok(Yh guestFn_st_le64),match Yh guestFn_st_le64 with Seq a b=>(YA a,YA b)|_=>(0,0)end).
Lemma Yl6S {F}(s:state 64 F)hp r size:mapped s ->YaB s hp r ->Yaw r=size ->ripe s(Yo r)size.
Proof.
intros M(_&_&_& (_&_&_&_&_&Shape))B;rewrite B in Shape.
destruct Shape as[(Lay&Head&Empty)|(pos&next& (Fresh&root&live&tag& ((Ix&_) &_)) &_)].
- pose proof Lay as(_&_&_&_&_&S0&_&_&S40&_&S48).
assert(S56:Yan s(Yo r)56(n2w 0)).
{ split;[|exact Empty];pose proof(proj1 S48)as D48;pose proof(proj1(Head 64(n2w 1)ltac:(auto)))as D64;rewrite(proj2 M)in*;exact(YkbL _ D48 D64). }
exists(array_nodes(table_arrays_at r)),(n2w 0),(fun _=>False),(fun _=>n2w 0);split;[exact S0|split;[exact S40|split;[exact S56|intro Bad;contradiction(Bad eq_refl)]]].
- pose proof(proj1 Fresh)as Lay.
destruct Lay as(_&_&_&_&_&S0&_&_&S40&_).
destruct Ix as(_&_&_&_&_&_&S56& (Tree&Top&_) &_).
exists(array_nodes(table_arrays_at r)),root,live,tag;split;[exact S0|split;[exact S40|split;[exact S56|intros _;split;[exact Tree|exact Top]]]].
Qed.
Section Index.
Context {F:Type}.
Definition placed_index(hp:word 64)r(buf:word 64)(s:state 64 F):=mapped s/\FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) /\YaB s hp r/\Ya s(strlit "kb")buf.
Lemma Yl6T p s t hp r buf:YvZ p ->w2n buf+64<=dimword 64 ->Yaw r=60 -> (forall b n,YV r b n ->YU b n buf 64) ->placed_index hp r buf s ->evaluate(p,s)=(None,t) ->placed_index hp r buf t.
Proof.
intros Piece Fit Sz Apart(M&Name&Ready&K)Run.
destruct(YKo s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YI _ _ _ _ Run M)|split;[|split;[|unfold Ya;rewrite Loc;exact K]]].
- rewrite<-Name;refine(ProtectedGlobal.globals_check_sound _ _(Yuj _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];vm_compute;reflexivity.
- pose proof Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg(Lo&Hi).
specialize(Apart b n Seg);unfold YU in Apart;apply Around;lia.
Qed.
Implicit Type s:state 64 F.
Lemma Yl6U s args:mapped s ->Yl63 s(strlit "st_le64")args 200.
Proof.
intros M body ls rt En;pose proof(Yte s "st_le64" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(X:exists a b,Yh guestFn_st_le64=Seq a b)by(eexists;eexists;vm_compute;reflexivity).
change(calm(set_locals ls(dec_clock s))(Yh guestFn_st_le64)200).
assert(P32:forall(y:state 64 F)xs,mapped y ->Yl63 y(strlit "st_le32")xs 40).
{ intros y xs My b1 l1 r1 E1;pose proof(Yte y "st_le32" _ b1 l1 r1 _ My E1 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|by_quote]. }
let q:=eval cbn[Yh guestFn_st_le64 body]in(Yh guestFn_st_le64)in change(Yh guestFn_st_le64)with q.
by_seq 60 130;[lia|by_drop 40;[fee|exact(P32(set_locals ls(dec_clock s))_ M)]|intros u _ Mu _].
by_seq 60 40;[lia|by_drop 40;[fee|exact(P32 _ _ Mu)]|intros;by_quote].
Qed.
Lemma Yl6V s p:mapped s ->YvZ p ->calm s p 40000.
Proof.
intros M[->|[->| ->]].
- change(calm s(panLang.Call(Some(None,None))(strlit "st_le64")[Var Local(strlit "kb");Var Global(strlit "bal_index")])40000);by_drop 200;[fee|exact(Yl6U s _ M)].
- lazymatch goal with|-calm ?y ?p ?b=>let q:=eval hnf in p in change(calm y q b)end;by_drop(Yl6K 20);[vm_compute;discriminate|exact(Yl6L s _ _(Const(n2w 20))20 M eq_refl ltac:(vm_compute;reflexivity))].
- lazymatch goal with|-calm ?y ?p ?b=>let q:=eval hnf in p in change(calm y q b)end;by_drop(Yl6K 32);[vm_compute;discriminate|exact(Yl6L s _ _(Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity))].
Qed.
Lemma Yl6W key sh w q:floor_ok q=true ->@takes F(DecCall key sh(strlit "alloc")[panLang.Const w]q)(w2n w+0).
Proof.
intro Fl;apply Yl4G;[|exact(Yl4C q Fl)].
intros s body ls rt z v M H En B;pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w0& -> &Lw).
pose proof(Yte s "alloc" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
exact(YTL(set_locals ls(dec_clock s))z w v M H(proj1 Lw)B).
Qed.
Lemma Yl6X:@takes F(Yq7 true)(0+(32+0)).
Proof.
unfold Yq7;apply Yl4G;[|change 32 with(w2n(n2w 32:word 64));apply Yl6W;vm_compute;reflexivity].
intros s body ls rt z v M H En B;pose proof(Yte s "get_pre_tx_storage" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
destruct(Yl4C(Yh guestFn_get_pre_tx_storage)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock s))z _ M H B eq_refl)as(X&Y).
split;[change(room(set_locals ls(dec_clock s)))with(room s)in X;exact X|exact Y].
Qed.
Definition Yl6Y:N:=200000.
Theorem Yl6Z(s:state 64 F)hp r buf:mapped s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) ->YaB s hp r ->Yaw r=60 -> (forall b n,YV r b n ->YU b n buf 64) ->calm s(Yh guestFn_idx_start_storage)Yl6Y.
Proof.
intros M KB Fit Name Ready Sz Apart.
change(calm s(Dec(strlit "kb")One(Var Global Ybm)(Seq Ye0O(Seq(Ye0P(strlit "addr")8 20)(Seq(Ye0P(strlit "key")28 32) (DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(Yag true);Var Local(strlit "kb")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "m")))))Skip)(Yq7 true)))))))Yl6Y).
unfold Yl6Y;by_dec 199000;[fee|].
intros v V _;cbn[eval]in V;rewrite KB in V;injection V as<-.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(P:placed_index hp r buf s1)by(split;[exact M|split;[exact Name|split;[exact(Yeuz s s1 eq_refl eq_refl eq_refl hp r Ready)|unfold Ya,s1;apply YnZ]]]).
clearbody s1.
by_seq 40000 150000;[lia|refine(Yl6V s1 _(proj1 P)_);unfold YvZ;auto|intros u E _ _].
lazymatch type of E with evaluate(?q,_)=_=>assert(E':placed_index hp r buf u)by(refine(Yl6T q s1 u hp r buf _ Fit Sz Apart P E);unfold YvZ;auto)end;clear E;rename E' into E;clear P;rename E into P;clear s1.
by_seq 40000 100000;[lia|refine(Yl6V u _(proj1 P)_);unfold YvZ;auto|intros u1 E _ _].
lazymatch type of E with evaluate(?q,_)=_=>assert(E':placed_index hp r buf u1)by(refine(Yl6T q u u1 hp r buf _ Fit Sz Apart P E);unfold YvZ;auto)end;clear E;rename E' into E;clear P;rename E into P;clear u.
by_seq 40000 50000;[lia|refine(Yl6V u1 _(proj1 P)_);unfold YvZ;auto|intros u E _ _].
lazymatch type of E with evaluate(?q,_)=_=>assert(E':placed_index hp r buf u)by(refine(Yl6T q u1 u hp r buf _ Fit Sz Apart P E);unfold YvZ;auto)end;clear E;rename E' into E;clear P;rename E into P;clear u1.
destruct P as(Mu&Nm&Rd&Kb).
by_bind get60 200;[unfold get60;fee| |].
- refine(get_calm u _(Yo r)(ValWord buf)60 get60 Mu _(Yl6S u hp r 60 Mu Rd Sz)(fun x=>quick60 x _)).
cbn[extra.OPT_MMAP eval];rewrite Nm,Kb;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ Yl6X eq_refl)].
Qed.
End Index.
Print Assumptions Yl6Z.
End QdVb.
Module QdVc.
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
Import QN QT QU Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ QWq.
Import list.
Import Qvg.
Import QN QT QU Qbe Qf0 Qab QaQ QQ QJ QWq Qef.
Import panSem.
Import QeN QbX QJ QaX QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import QcK Qks Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QU QQ QaX QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QU QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import QU Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QmN QS7.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qoz QgQ Qay Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN Qas QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdFw.
Import QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import QdDo QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import Qsx QoT Qhj Qem QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7 QWO Qks.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker Qjy.
Import QJ Qef Qvg Qab QaM QT QU.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVX QdVZ QdVb.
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
Lemma ensure_takes:@takes F YDp(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YDp in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl6W k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl4F;[reflexivity|apply(Yl4K 12);vm_compute;reflexivity|apply Yl4C;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YDp))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YIN s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8r en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl5z _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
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
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End QdVc.
Module QdVd.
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
Import QN QT QU Qda Qbe Qf0 QTP Q1d QaN Qab QsX Q5M QaQ QQ QarK.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ QaN Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
Import Q5M QarK QaN Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV QdVW QdVX.
Definition short_vector(L:N)(l:word 64)(n:N):=ordinaryDomain(l+n2w 8)%w ->n<=L.
Definition upsert_fee(L:N):N:=150+(19*(L+1)+push_fee).
Lemma upsert_calm {F}(L:N)(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->short_vector L l n ->calm s(Yh guestFn_lst_upsert_idx)(upsert_fee L).
Proof.
intros M Lh E Li Short.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YwP Y86))))(upsert_fee L));unfold upsert_fee.
by_dec(140+(19*(L+1)+push_fee));[fee|].
intros v V _;specialize(Short(proj1(Yl6N s l 8 v M Lh V))).
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YEN s l 8 _ v Lh Nn V)as ->.
by_dec(130+(19*(L+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lh).
pose proof(YEN _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(19*(L+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Lh|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YXm s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+19*(L+1))(40+push_fee);[lia| |].
- unfold YwP;refine(YYv _ _ _ _ _(charged_once(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard Ye0J 50 15 eq_refl _ n y(conj I Py))).
{ transitivity(60+19*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i 40 Ih Ph Eh)|].
intros z r Run Rep;pose proof(Ye0K(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YFJ YwP eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YXm y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Y86;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(Yte q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YXm q _ l n eq_refl Lq2)).
Qed.
Lemma remove_calm {F}(L:N)(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->short_vector L l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee L).
Proof.
intros M Lh E Li Short.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0)))))))(remove_fee L)).
by_dec(step_fee+50+(4+15)*(L+1));[unfold remove_fee;fee|].
intros v V _;specialize(Short(proj1(Yl6N s l 8 v M Lh V))).
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v Lh Nn V)as ->.
by_dec(step_fee+40+(4+15)*(L+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(4+15)*(L+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(4+15)*(L+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YYv _ _ _ _ _(charged_once(walk_inv n l)remove_guard YLs step_fee 15 eq_refl _ n y I)).
{ transitivity(step_fee+20+(4+15)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl6P(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(Ye0C(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End QdVd.
Module QdVe.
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
Import QN QT QU Qbe Qf0 Q1d Qab QaQ QQ.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV QdVW QdVX QWO Qvg QqU Qab QHH QVI.
Import lemmas.
Import Q0l QSw Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVX QdVZ QdVb.
Import extra.
Import QWq Qks QeN Qat.
Import QqU SiteTracker QR8 QaxO Qvg Qjy QVI.
Import QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVW.
Import extra.
Import QdVW QdVc QdVd.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Definition short_lists {F}(L:N)(s:state 64 F)out(R:word 64->N->Prop):=forall l data used slots,R l 24 ->YLA s out l data used slots 40 ->short_vector L l used.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee(L:N):N:=300+(get20+(get32+(remove_fee L+del32))).
Theorem remove_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->short_lists L s out R ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros Inv Small M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee L+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yj s1=Yj s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee L+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee L+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(Fprior:Yj s2=Yj s)by exact F1;clearbody s2;unfold YeIK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee L+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee L+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee L)(130+del32);[lia| |].
- unfold YeIJ;by_drop(remove_fee L);[fee|].
intros body3 ls3 rt3 En3;pose proof(Yte s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(QdVd.remove_calm L _ lw used _ _ _ _(Small lw data used slots(Own2 lw eq_refl)_));[exact M3|reflexivity|reflexivity| |].
2:{ change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeIJ in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 s3);[reflexivity|exact I3]).
pose proof(YeLg X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yo r)32)by exact(YIN z3 w2 _ _ eq_refl eq_refl(Yl6A z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yo r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yo r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeII.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(Yte w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yo r)_(YIN w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YDp(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YDp in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl6W k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl4F;[reflexivity|apply(Yl4K 12);vm_compute;reflexivity|apply Yl4C;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YDp))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee(L:N):N:=ensure_fee+(get32+(500+(upsert_fee L))).
Theorem add_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->short_lists L s out R ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros Inv Small M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+(upsert_fee L)));[fee| |].
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YIN s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+(upsert_fee L)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8r en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(Fprior:Yj s2=Yj s)by exact F1;clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+(upsert_fee L));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;by_dec(230+(upsert_fee L));[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+(upsert_fee L));[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl5z _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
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
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind(upsert_fee L)100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(QdVd.upsert_calm L w lw used Mu eq_refl eq_refl _(Small lw data used slots Rl _))end.
2:{ change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
End QdVe.
Module QdVf.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ Qce Qag QaS.
Import alist.
Import Qhf.
Import QpU QiA Qbt Qax QAf QdMP QzV.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Least.
Context {F:Type}.
Definition Yl6a(s:state 64 F)(p:prog 64)(d:N):Prop:=forall t r,evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s/\has_heap t.
Lemma Yl6b(s:state 64 F)p d:mapped s ->has_heap s ->floor_ok p=true ->d=0 ->Yl6a s p d.
Proof. intros M H Ok ->t r E S;exact(Yl4C p Ok s t r M H E S). Qed.
Lemma Yl6c(s:state 64 F)key sh e q d:(forall v,eval s e=Some v ->Yl6a(set_var key v s)q d) ->Yl6a s(Dec key sh e q)d.
Proof.
intros Q t r E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;exact(Q v eq_refl z o B S).
Qed.
Lemma Yl6d(s:state 64 F)p q a b:straight p=true ->Yl6a s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yl6a u q b) ->Yl6a s(Seq p q) (a+b).
Proof.
intros O P Q t r E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;pose proof(Yl4E p s u _ O L S)as Bad;discriminate Bad.
- destruct(P u None L eq_refl)as(X&Y);destruct(Q u eq_refl Y t r E S)as(X2&Y2);split;[lia|exact Y2].
Qed.
Lemma Yl6e(s:state 64 F)e a b q d:(forall w,eval s e=Some(ValWord w) ->w=n2w 0) ->Yl6a s(Seq b q)d ->Yl6a s(Seq(If e a b)q)d.
Proof.
intros Z Q t r E S;apply(Q t r);[|exact S].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If e a b))in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try solve[injection E as<- <-;discriminate S].
rewrite(Z w eq_refl),(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;exact E.
Qed.
Lemma Yl6f(s:state 64 F)key sh f args q a b:mapped s -> (forall body ls rt z v,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+a<=room s/\has_heap z) -> (forall en,mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yl6a en q b) ->Yl6a s(DecCall key sh f args q) (a+b).
Proof.
intros M P Q t r E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
destruct(P body ls rt z _ ltac:(exists vs;auto)B)as(X&Y).
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;destruct(Q en(YI _ _ _ _ B M)Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)y o Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w+_<=_=>change(room w)with(room y)end;lia|exact Y2].
Qed.
Lemma Yl6g(s:state 64 F)dst f args b:mapped s ->has_heap s ->Yg8(panLang.Call(Some(dst,None))f args)=true -> (forall body ls rt z v,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+b<=room s/\has_heap z) ->Yl6a s(panLang.Call(Some(dst,None))f args)b.
Proof.
intros M H Pure P t r E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[| | | |v|eid exn|ev]|];cbn beta iota in E;try(injection E as<- <-;discriminate S).
destruct(P body ls rt z v ltac:(exists vs;auto)B)as(X&Y).
destruct(negb _)in E;[injection E as<- <-;discriminate S|].
destruct dst as[[kd key]|];[|injection E as<- <-;split;[exact X|exact Y]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|discriminate S].
destruct Y as(low&Al);destruct kd.
- split;[exact X|exists low;exact Al].
- assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg8 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkUp low z Al)as(hp&Hp&Rz).
lazymatch goal with|-room ?u+_<=_/\_=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkUq _ u Au)as Ru end.
split;[lia|eexists;exact Au].
Qed.
  Definition sharp(l:renv) (e:exp 64):rng:=match e with|Op asm.And[a;b]=>let x:=range l a in let y:=range l b in if andb(fst x=?snd x) (fst y=?snd y)then let v:=w2n(word_and(n2w(fst x):word 64) (word_and(n2w(fst y)) (word_1comp(n2w 0))))in(v,v)else range l e|_=>range l e end.
Lemma Yl6h a(x:word 64):ranged a(ValWord x) ->fst a=snd a ->n2w(fst a)=x.
Proof. intros R Q;unfold ranged,ValWord,inside in R;rewrite Q,N.leb_refl in R;rewrite<-(n2w_w2n x);f_equal;lia. Qed.
Lemma sharp_sound(s:state 64 F)l e v:knows s l ->eval s e=Some v ->ranged(sharp l e)v.
Proof.
intros K V;pose proof(range_sound s l K e v V)as Old;unfold sharp.
destruct e;try exact Old.
match goal with o:asm.binop|- _=>destruct o;try exact Old end.
match goal with es:list(exp 64) |- _=>destruct es as[|a[|b[|? ?]]];try exact Old end.
cbv zeta;destruct(andb _ _)eqn:Q;[|exact Old];apply andb_true_iff in Q as[Q1 Q2];apply N.eqb_eq in Q1,Q2.
cbn[eval extra.OPT_MMAP]in V;destruct(eval s a)as[u|]eqn:A;[|discriminate V];destruct(eval s b)as[w|]eqn:B;[|discriminate V].
pose proof(range_sound s l K a u A)as R;pose proof(range_sound s l K b w B)as R2.
destruct u as[[x]|?|? ?];try discriminate V;destruct w as[[y]|?|? ?];try discriminate V.
rewrite(Yl6h _ x R Q1),(Yl6h _ y R2 Q2);cbn in V;injection V as<-.
assert(G:forall y:word 64,ranged(w2n y,w2n y) (ValWord y))by(intro z;unfold ranged,ValWord,inside;cbn[fst snd];rewrite N.leb_refl;split;apply N.le_refl).
apply G.
Qed.
Definition both(a b:option N):option N:=match a,b with Some x,Some y=>Some(x+y)|_,_=>None end.
Fixpoint least fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>let base:=if floor_ok p then Some 0 else None in match p with|Dec x _ e q=>least fuel(setr x(sharp l e)l)q|Seq a q=>match a with|If e _ b=>if snd(flat(range l e))=?0 then least fuel l(Seq b q)else base|_=>if straight a then both(least fuel l a) (least fuel(behind a l)q)else base end|DecCall x _ f args q=>both(if Ydc f alloc_name then match args with[e]=>Some(fst(flat(range l e)))|_=>None end else match FLOOKUP Yi f with Some(ps,(b,_))=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then least fuel(List.combine(List.map fst ps) (List.map(range l)args))b else None|None=>None end) (least fuel(rdrop x l)q) |panLang.Call(Some(_,None))f args=>if andb(Yg8 p) (negb(Ydc f alloc_name))then(match FLOOKUP Yi f with Some(ps,(b,_))=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then least fuel(List.combine(List.map fst ps) (List.map(range l)args))b else None|None=>None end)else base|_=>base end end.
Lemma Yl6i(s:state 64 F)p d:mapped s ->has_heap s ->(if floor_ok p then Some 0 else None)=Some d ->Yl6a s p d.
Proof. intros M H Q;destruct(floor_ok p)eqn:Ok;[injection Q as<-;exact(Yl6b s p 0 M H Ok eq_refl)|discriminate Q]. Qed.
Theorem Yl6j fuel:forall p l d(s:state 64 F),least fuel l p=Some d ->mapped s ->has_heap s ->knows s l ->Yl6a s p d.
Proof.
induction fuel as[|fuel IH];intros p l d s Q M H K;[discriminate Q|].
pose proof(Yl6i s p d M H)as Base.
assert(Callee:forall f args a body ls rt z v,match FLOOKUP Yi f with Some(ps,(b,_))=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then least fuel(List.combine(List.map fst ps) (List.map(range l)args))b else None|None=>None end=Some a ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+a<=room s/\has_heap z).
{ intros f args a body ls rt z v Q1(vs&Args&L&_)B;rewrite(proj1 M)in L.
pose proof(ranges_args s l args K vs Args)as Rs.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b0 r]]|];[|discriminate Q1].
destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
destruct(andb _ _)eqn:Ok in Q1;[|discriminate Q1];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
refine(IH _ _ _(set_locals _(dec_clock s))Q1 M H _ z _ B eq_refl).
apply(knows_args F _ _ vs);[exact Di|exact Rs|rewrite !length_map;exact Le|reflexivity]. }
destruct p as[|y sh e p|vk y e|y op es|a e|a e|a e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op a e| |n1 n2];cbn[least]in Q;try exact(Base Q).
- apply Yl6c;intros v V;exact(IH p _ d(set_var y v s)Q M H(knows_set s l _ _ v K(sharp_sound s l _ v K V))).
- assert(Straight:(if straight p1 then both(least fuel l p1) (least fuel(behind p1 l)p2)else if floor_ok(Seq p1 p2)then Some 0 else None)=Some d ->Yl6a s(Seq p1 p2)d).
{ intro R;destruct(straight p1)eqn:O;[|exact(Base R)].
destruct(least fuel l p1)as[a|]eqn:Q1;[|discriminate R];destruct(least fuel _ p2)as[b|]eqn:Q2;[|discriminate R];injection R as<-.
refine(Yl6d s p1 p2 a b O(IH _ _ _ _ Q1 M H K)_);intros u E Hu.
exact(IH p2 _ b u Q2(YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)). }
destruct p1;try exact(Straight Q).
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z|_];[|exact(Base Q)].
refine(Yl6e s _ _ _ _ _ _(IH _ _ _ _ Q M H K));intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
apply w2n_eq_0;lia.
- destruct kind as[[dst[h|]]|];try exact(Base Q).
destruct(andb _ _)eqn:Ok in Q;[|exact(Base Q)];apply andb_true_iff in Ok as[Pure _].
refine(Yl6g s dst f args d M H Pure _);intros body ls rt z v En B;exact(Callee f args d body ls rt z v Q En B).
- unfold both in Q;match type of Q with match ?u with _=>_ end=_=>destruct u as[a|]eqn:Q1;[|discriminate Q]end.
destruct(least fuel _ p)as[b|]eqn:Q2;[|discriminate Q];injection Q as<-.
refine(Yl6f s y sh f args p a b M _ _).
2:{ intros en Me He Oth;exact(IH p _ b en Q2 Me He(other_locals l y s en K Oth)). }
intros body ls rt z v En B;pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
destruct(Yc8 f alloc_name)as[->|_].
+destruct args as[|e[|? ?]];try discriminate Q1;injection Q1 as<-.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w& -> &Lw).
assert(body=Yh guestFn_alloc)as ->by exact(Yte s "alloc" _ body ls rt _ M En alloc_code).
destruct(YTL(set_locals ls(dec_clock s))z w v M H(proj1 Lw)B)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
split;[|exact Y].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[u|]eqn:V;[|discriminate Args];injection Args as ->.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;lia.
+exact(Callee f args a body ls rt z v Q1 En B).
Qed.
End Least.
Import QWq.
Definition account_bytes:N:=Eval vm_compute in match least 60[]YDp with Some n=>n|None=>0 end.
Print account_bytes.
Lemma Yl6k {F} (s:state 64 F):mapped s ->has_heap s ->Yl6a s YDp account_bytes.
Proof. intros M H;exact(Yl6j 60 YDp[]account_bytes s ltac:(vm_compute;reflexivity)M H(knows_none F s)). Qed.
End QdVf.
Module QdVg.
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
Import QN QT QU Qbe Qf0 Qae Qad QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QG.
Import QN QT QU Qad QQ Qae Qab QgM Qjy QJ QaQ Qau QcH QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qao Qay QBQ QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV QY Qkb QiP QmI Qpj QoC.
Import Base.
Import QmZ Qfv QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QcZ QaDz QbX QtM.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qfv Qat QCf QAW QQ.
Import QcJM QcJI QcJJ QwW QoC QcJL QcJN.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Qe4 QBQ Qao QbM Qay Qcz Qcg Q83 QdVU QiA Qatn QnC.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition Yl6l:N:=IRSeedRate.ensure_price.
Definition bytes:N:=QdVf.account_bytes.
Definition YQ1:N:=Eval vm_compute in Yl6l/bytes+1.
Print YQ1.
Lemma rate_covers:Yl6l<=YQ1*bytes/\12<=YQ1.
Proof. vm_compute;split;discriminate. Qed.
Local Opaque YQ1.
Lemma Yl6m {F}(X:word 64->N->Prop)(s:state 64 F)hp acc rows R out Q:Yqa X s hp acc rows R out Q ->Yn s hp/\w2n hp<=w2n Yy/\has_heap s.
Proof.
intros Rd;pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&Lim);split;[exact H|split;[exact Lim|]].
exists 0;exists hp;split;[exact H|split;[lia|]];exact Lim.
Qed.
Lemma Yl6n {F}(X:word 64->N->Prop)(s t:state 64 F)hp acc rows R out Q addr ptr k:Yqa X s hp acc rows R out Q ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->source_work YA(Yh guestFn_bal_ensure_account)s=Some k ->k+YQ1*room t<=QdVe.ensure_fee+YQ1*room s.
Proof.
intros Rd M A E W;destruct(Yl6m X s hp acc rows R out Q Rd)as(_&_&Hh).
pose proof(proj1(proj2 Rd))as(Acc&_&AS).
pose proof(YeM2 s hp acc rows R _ AS)as Outer.
destruct(Ye8r s t acc addr ptr _ M Acc A Outer E)as[(_&Fr)|(entry&fin&_&Run&Fe&_&Ft)].
- assert(Rt:room t=room s)by(change(room(Yj t)=room(Yj s));rewrite Fr;reflexivity).
pose proof(QdVe.ensure_calm X s acc addr M Acc A(Yl6H s hp acc _ _ M AS)M Hh t _ k E eq_refl ltac:(lia)W)as B.
rewrite Rt;lia.
- assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(QdVf.Yl6k entry Me He fin _ Run eq_refl)as(Less&_).
assert(R1:room fin=room t)by(change(room(Yj fin)=room(Yj t));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj s));rewrite Fe;reflexivity).
pose proof(YaIV _ 2 IRSeedRate.table_lookup_sound _ _ IRSeedRate.ensure_checked s _ t k M E ltac:(discriminate)W)as Flat.
change IRSeedRate.ensure_price with Yl6l in Flat;change QdVf.account_bytes with bytes in Less.
pose proof(proj1 rate_covers)as Cov;rewrite R1,R2 in Less.
pose proof(N.mul_le_mono_l _ _ YQ1 Less);lia.
Qed.
  Definition read_rest:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 8)]);Var Local(strlit "slot");Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition rest_fee:N:=60800.
Lemma Yl6o {F}(X:word 64->N->Prop)(s:state 64 F)hp acc rows R out Q rec slot:Yqa X s hp acc rows R out Q ->mapped s ->YAc rows rec ->FLOOKUP(locals s)(strlit "ad")=Some(ValWord rec) ->FLOOKUP(locals s)(strlit "slot")=Some(ValWord slot) ->Ycl YQ1 s read_rest rest_fee.
Proof.
intros Rd M(r&Hr)Ad Sl;destruct(Yl6m X s hp acc rows R out Q Rd)as(Hp&Lim&Hh).
destruct(read_total _ _ _ _ _(proj2(proj2 Rd))rec r Hr)as(q&Hq).
destruct(read_named _ _ _ _ _(proj2(proj2 Rd))rec q Hq)as(Cell&_).
unfold read_rest;eapply YiT;[apply YiA|].
- apply(alive_call YQ1 s _ _ _ QM3.YmN 0 M).
+intros body ls rt(vs&Args&Look&_).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ad,Sl in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args.
destruct(classical_dec _)in Args;[|discriminate Args];rewrite Cell in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeIH in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch goal with|-Ycl _ ?w _ _=>pose proof(YLV X s w hp acc rows R out Q eq_refl Rd)as Rw;pose proof(read_ready _ _ _ _ _(proj2(proj2 Rw))rec q Hq)as(_& (Ready&_) &_);refine(QM3.YkbU YQ1 w hp q(Word(n2w 1)) (proj2 rate_covers)_ Hh eq_refl)end.
split;[exact M|split;[reflexivity|split;[exact Hp|split;[exact Lim|exact Ready]]]].
+vm_compute;reflexivity.
+intros dst tag key h Bad;discriminate Bad.
+intros dst tag key h en Bad;discriminate Bad.
- intros u _ Hu o t k E Nt W A;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(_<=? _)in E;injection E as<- <-;[|discriminate A].
split;[|assumption].
rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
change(room(empty_locals u))with(room u);reflexivity.
- vm_compute;discriminate.
Qed.
  Definition Yl6p:N:=Eval vm_compute in 100+QdVe.ensure_fee+rest_fee.
Print Yl6p.
Lemma Yl6q:Yl6p=100+QdVe.ensure_fee+rest_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma Yl6r:Yh guestFn_add_storage_read=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]read_rest.
Proof. reflexivity. Qed.
Lemma Yl6s:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac steps:=repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end.
Theorem read_paid {F}(X Y:word 64->N->Prop)(start s z:state 64 F)hp acc rows R out Q parts records zones key slot ret k:mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start(Yh guestFn_add_storage_read)s ->Yqa X s hp acc rows R out Q ->YA3 X Y s hp acc rows R Q parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot -> (forall a,YcI key 20 a ->exists b n,(X b n/\Y b n) /\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_add_storage_read,s)=(Some(panSem.Return ret),z) ->source_work YA(Yh guestFn_add_storage_read)s=Some k ->k+YQ1*room z<=Yl6p+YQ1*room s.
Proof.
intros M0 Base Root Rd Wc K SL QK FitK Run W;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_add_storage_read)s)as At.
rewrite Yl6r in Run,W;rewrite Yl6r in At.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ Run W)as(vs&b&ls&rt&val&z1&u&j&h&Args&Look&Call1&J&Tail&Hw&Kk).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs' &b' &ls' &rt' &val' &z1' &u' &Args' &Look' &Visit&Call1' &_&Tail' &Exit&_).
rewrite Args in Args';injection Args' as<-;rewrite Look in Look';injection Look' as<- <- <-;rewrite Call1 in Call1';injection Call1' as<- <-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yl6s in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YA3 X Y en hp acc rows R Q parts records zones)by exact(Yht1 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
destruct(Yht3 X Y start en z1 hp acc rows R out Q parts records zones key w M0 Base(reached_trans _ _ _ _ _ _ Root Visit)Ren Wen eq_refl QK FitK Call1)as(hp1&rows1&Q1&parts1&records1&zones1&Le1&Val&R1&W1&Keep1).
pose proof(Yl6n X en z1 hp acc rows R out Q key w j Ren M eq_refl Call1 J)as P1.
change(room en)with(room s)in P1.
cbv zeta in Tail,Hw.
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(R2:Yqa X s2 hp1 acc rows1 R out Q1)by exact(YLV X z1 s2 hp1 acc rows1 R out Q1 eq_refl R1).
assert(M2:mapped s2)by exact(YI _ _ _ _ Call1 M).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YnZ).
assert(Sl2:FLOOKUP(locals s2)(strlit "slot")=Some(ValWord slot))by(unfold s2;rewrite Yke by discriminate;exact SL).
destruct(Yl6o X s2 hp1 acc rows1 R out Q1 w slot R2 M2 Val Ad2 Sl2 _ _ _ Tail ltac:(discriminate)Hw eq_refl)as(P2&_).
change(room s2)with(room z1)in P2.
rewrite Tail in Tail';injection Tail' as<-.
assert(Rz:room z=room u)by(change(room(Yj z)=room(Yj u));rewrite Exit;reflexivity).
rewrite Rz,Kk;steps;rewrite Yl6q;lia.
Qed.
Lemma Yl6t {F} f es(s t:state 64 F)k:evaluate(Call(Some(None,None))f es,s)=(None,t) ->source_work YA(Call(Some(None,None))f es)s=Some k ->exists vs b ls rt v z j,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ source_work YA b(set_locals ls(dec_clock s))=Some j/\t=set_locals(locals s)z/\k=YA(Call(Some(None,None))f es)+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(Yaz YA b entry)as(j&J);rewrite J in W.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];cbn beta iota in E,W;try discriminate E.
all:try(destruct(negb _)in E;[discriminate E|]).
all:injection E as<-;do 7 eexists;repeat split;try eassumption.
all:injection W as<-;lia.
Qed.
Theorem Yl6u {F}(X Y:word 64->N->Prop)(s z:state 64 F)hp acc rows R out Q key ret k:Yqa X s hp acc rows R out Q ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_add_touched_account,s)=(Some(panSem.Return ret),z) ->source_work YA(Yh guestFn_add_touched_account)s=Some k ->k+YQ1*room z<=Yl6p+YQ1*room s.
Proof.
intros Rd M K Run W;rewrite touch_body_shape in Run,W.
destruct(QdUs.seq_split _ _ _ _ _ _ Run W)as[(a&Bad&_)|(u&a&h&E1&W1&E2&W2&Kk)].
{ exfalso;rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad.
repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x end;discriminate Bad. }
destruct(Yl6t _ _ _ _ _ E1 W1)as(vs&b&ls&rt&v&y&j&Args&Look&Body&J& -> & ->).
pose proof E1 as E1';destruct(Yhsz _ _ _ _ E1')as(vs2&b2&ls2&sh2&v2&z2&Args2&Look2&_&BodyP&Shp&_).
rewrite Args in Args2;injection Args2 as<-;rewrite Look in Look2;injection Look2 as<- <- <-;rewrite Body in BodyP;injection BodyP as<- <-.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yl6s in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct v as[[w]|vs'|nm fs];try discriminate Shp.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
pose proof(Yl6n X en y hp acc rows R out Q key w j Ren M eq_refl Body J)as P1.
change(room en)with(room s)in P1.
assert(P2:h=YA(panLang.Return(Const(n2w 0))) /\room z=room y).
{ rewrite evaluate_eqn in E2;cbn[evaluate_body eval]in E2;destruct(_<=? _)in E2;[injection E2 as<- <-|discriminate E2].
rewrite YaO in W2;cbn[work_layer]in W2;injection W2 as<-;split;reflexivity. }
destruct P2 as(-> & ->);rewrite Kk;steps;rewrite Yl6q;unfold rest_fee;lia.
Qed.
End QdVg.
Module QdVh.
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
Import QN QT QQ QaQ Qad QJ QG QaT Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qay Qao Qab Qai Qlv.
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
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qai Qem Qgc QeN Qcn Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qai Qem Qgc QeN Qcn QMv QdJG QdJH QcR Qfl QaP QbM QdJa Qcz Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qff Qad.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC b ->YbZ QG.entry_call start Yeb(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdC u ->has_heap u).
{ intros u Ru;destruct(YkVJ start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yam tx_guard s)eqn:En.
2:{ change Yeb with(While tx_guard YdC)in Work;rewrite YaO in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Entry:has_heap s/\ room s<=251658241).
{ unfold Yam in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start YdC(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(YkVJ start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(Ytr s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard YdC(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YD6 YdC eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YA(While tx_guard YdC))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:Yyx C YdC b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End QdVh.
Module QdVi.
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
Import QN QT QU Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QG.
Import QN QT QU Qab QgM Qjy QJ QaQ QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qao Qay Qa8 Qk9 QiF QaC Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP QoC Qek.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW.
Import QcJM QcJI QeS QaC QwW QoC Qek Qas7 QcJN.
Import Qa8 Qao QbM Qay Qcz Qcg Q83 QdVU QiA QnC.
Import QaP QcJN QcJc QdVg.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YQ1.
  Section Rounds.
Context {F:Type}.
Variable C:N.
Implicit Types s t u:state 64 F.
Theorem Yl6v g body(I:state 64 F ->N ->Prop)row flat: (forall s n v r u k,I s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YA body(dec_clock s)=Some k ->k<=flat/\r<>Some panSem.Continue/\r<>Some panSem.Break/\(r=None ->k+C*room u<=row+C*room s/\exists m,m<n/\I u m)) ->forall n s,I s n ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While g body)s=Some k ->k+(match r with None=>C*room t|_=>0 end)<=flat+YA(While g body)+(YA(While g body)+row)*n+C*room s.
Proof.
intros Step n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Is r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(Step _ _ _ _ _ _ Is G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)K B nt J)as(Fl&Nc&Nb&Next).
rewrite<-YaO,J in W.
destruct res as[res|].
- destruct res;cbn[Ykh]in W;try solve[exfalso;first[exact(Nc eq_refl)|exact(Nb eq_refl)]];try solve[injection W as<-;injection E as<- <-;lia].
- destruct(Next eq_refl)as(Pd&m&Lt&Iu);cbn[Ykh]in W.
destruct(Yaz YA(While g body)u)as[h H].
pose proof(IH m Lt u Iu _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Rounds.
Lemma bound_none {F} key sh f es q(s t:state 64 F)k:evaluate(DecCall key sh f es q,s)=(None,t) ->source_work YA(DecCall key sh f es q)s=Some k ->exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YA b(set_locals ls(dec_clock s))=Some j/\ evaluate(q,set_var key val(set_locals(locals s)z))=(None,u) /\ source_work YA q(set_var key val(set_locals(locals s)z))=Some h/\ t=YcX s u key/\k=YA(DecCall key sh f es q)+(j+h).
Proof.
intros E W;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&A&L&B&Q&Tq).
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E,W.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,B in E;rewrite B in W.
destruct(_&&_)%bool in E,W;[|discriminate E].
rewrite<-?YaO in W.
destruct(Yaz YA b(set_locals ls(dec_clock s)))as(j&J);rewrite J in W.
cbn beta iota in W;lazymatch type of W with context[source_work YA q ?en]=>destruct(Yaz YA q en)as(h&H);rewrite H in W end;injection W as<-.
exists vs,b,ls,rt,val,z,u,j,h;repeat split;assumption||reflexivity.
Qed.
Lemma Yl6w {F} p q(s t:state 64 F)k:evaluate(Seq p q,s)=(None,t) ->source_work YA(Seq p q)s=Some k ->exists u a b,evaluate(p,s)=(None,u) /\source_work YA p s=Some a/\evaluate(q,u)=(None,t) /\source_work YA q u=Some b/\k=1+(a+b).
Proof.
intros E W;destruct(seq_none _ _ _ _ E)as(u&P&Q);rewrite YaO in W;cbn[work_layer]in W;rewrite P in W;rewrite<-!YaO in W.
destruct(Yaz YA p s)as(a&A),(Yaz YA q u)as(b&B);rewrite A,B in W;injection W as<-.
exists u,a,b;repeat split;assumption.
Qed.
Lemma Yl6x {F} e p q(s t:state 64 F)k w:eval s e=Some(ValWord w) ->evaluate(If e p q,s)=(None,t) ->source_work YA(If e p q)s=Some k ->exists a,evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,t) /\source_work YA(if negb(bool_decide(w=n2w 0))then p else q)s=Some a/\k=YA(If e p q)+a.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;rewrite G in E,W.
rewrite<-?YaO in W;unfold ValWord in E,W;cbv beta iota in E,W;destruct(bool_decide(w=n2w 0));cbn[negb]in*.
- destruct(Yaz YA q s)as(a&A);rewrite A in W;injection W as<-;exists a;repeat split;assumption.
- destruct(Yaz YA p s)as(a&A);rewrite A in W;injection W as<-;exists a;repeat split;assumption.
Qed.
Definition Yl6y:N:=Eval vm_compute in match Yda Ytj(Yh guestFn_htab_item)with Some n=>n|None=>0 end.
Print Yl6y.
Lemma item_quote:Yda Ytj(Yh guestFn_htab_item)=Some Yl6y.
Proof. vm_compute;reflexivity. Qed.
Definition Yl6z src name f args:prog 64:=match record_loop src name f args with While _ p=>p|p=>p end.
Theorem Yl70 {F}(X Y:word 64->N->Prop)(root:prog 64)(start u:state 64 F)hp0 hpr acc R out r src name f args C fee:name<>src ->name<>strlit "i" ->src<>strlit "i" ->name<>strlit "cap" ->YaB u hpr r ->(forall b n,YV r b n ->X b n) -> (forall s t key val k,reached root start(Call(Some(None,None))f args)s ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)name=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg(Yaw r)(YV r)key ->evaluate(Call(Some(None,None))f args,s)=(None,t) ->source_work YA(Call(Some(None,None))f args)s=Some k ->k+C*room t<=fee+C*room s/\cataloging X Y u hp0 acc R out t) ->forall s t i cap k,reached root start(Yl6z src name f args)s ->cataloging X Y u hp0 acc R out s ->Ya s src(Yo r) ->Ya s(strlit "i")i ->Ya s(strlit "cap")cap ->evaluate(Yl6z src name f args,s)=(None,t) ->source_work YA(Yl6z src name f args)s=Some k ->k+C*room t<=(Yl6y+fee+100)+C*room s/\cataloging X Y u hp0 acc R out t/\Ya t src(Yo r) /\Ya t(strlit "i")(i+n2w 1)%w/\Ya t(strlit "cap")cap.
Proof.
intros N1 N2 N3 N4 Ready Sub Step s t i cap k Root Inv T Ii Cc Run Wk.
unfold Yl6z,record_loop in Root,Run,Wk.
pose proof Inv as(M&Dom&_&Same).
destruct(bound_none _ _ _ _ _ _ _ _ Run Wk)as(vs&b&ls&rt&v&z&w&j&h&Args&Look&Item&J&Tail&Hw& -> & ->).
destruct(run_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Item)as(Ck0&Sh1&Sh2).
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local src;Var Local(strlit "i")]b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|]];exact Ck0. }
pose proof(reached_child _ _ _ _ _ _ Root(continuation_run name(Comb[One;One;One])_ _ _ s b ls rt v z Entry Item Sh1 Sh2))as Rt.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Ii in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yh guestFn_htab_item,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look.
destruct(_&&_)%bool eqn:Fits in Look;[|discriminate Look].
injection Look as<- <- _.
lazymatch type of Item with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YdY _ Ywd _ _ item_quote en _ _ _ M Item ltac:(discriminate)J)as Pj.
pose proof(Yht8 en z v(proj1 M)Item)as Fz.
assert(View:Yble en(Yo r)(Ycg(Yaw r)(YV r))).
{ apply(Ye4X u hpr r Ready en Dom);intros b0 n0 a0 Seg Ca;exact(Same b0 n0 a0(Sub b0 n0 Seg)Ca). }
pose proof(Yblf en z(Yo r)i _ v eq_refl eq_refl View Item)as Cases.
set(s1:=set_var name v(set_locals(locals s)z))in*.
assert(Cz:code z=code en)by(destruct(evaluate_invariants _ _ _ _ Item)as(_&_&_&_&_&_&Ck&_);exact Ck).
assert(I1:cataloging X Y u hp0 acc R out s1)by(refine(YOC X Y u s s1 hp0 acc R out Cz _ Inv);transitivity(Yj z);[reflexivity|exact Fz]).
assert(Rm1:room s1=room s)by(change(room(Yj z)=room(Yj s));rewrite Fz;reflexivity).
assert(V1:FLOOKUP(locals s1)name=Some v)by(unfold s1;apply YnZ).
assert(Keep1:forall x a,x<>name ->Ya s x a ->Ya s1 x a)by(intros x a Nx Hx;unfold Ya,s1;rewrite Yke by congruence;exact Hx).
pose proof(Keep1 src _(fun e=>N1(eq_sym e))T)as T1;pose proof(Keep1(strlit "i")_(fun e=>N2(eq_sym e))Ii)as Ii1;pose proof(Keep1(strlit "cap")_(fun e=>N4(eq_sym e))Cc)as Cc1.
change(reached root start(Seq(If(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))(Call(Some(None,None))f args)panLang.Skip) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)])))s1)in Rt.
clearbody s1.
destruct(Yl6w _ _ _ _ _ Tail Hw)as(m&a&c&Guard&Wa&Next&Wc& ->).
assert(Im:a+C*room m<=(20+fee)+C*room s/\cataloging X Y u hp0 acc R out m/\locals m=locals s1).
{ destruct Cases as[->|(key&val& -> &Own)].
- assert(G:eval s1(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite V1;reflexivity).
destruct(Yl6x _ _ _ _ _ _ _ G Guard Wa)as(a1&R1&W1& ->).
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in R1,W1.
rewrite evaluate_eqn in R1;cbn[evaluate_body]in R1;injection R1 as<-.
rewrite YaO in W1;cbn[work_layer]in W1;injection W1 as<-.
split;[rewrite Rm1;apply N.add_le_mono_r;steps;lia|split;[exact I1|reflexivity]].
- assert(G:eval s1(Cmp NotEqual(RField 0(Var Local name))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite V1;reflexivity).
destruct(Yl6x _ _ _ _ _ _ _ G Guard Wa)as(a1&R1&W1& ->).
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in R1,W1.
destruct(Step s1 m key val a1 ltac:(eapply reached_child;[eapply reached_child;[exact Rt|apply seq_left_run]|exact(branch_run _ _ _ s1(n2w 1)G)])I1 V1 Own R1 W1)as(P1&I2).
split;[rewrite Rm1 in P1;steps;lia|split;[exact I2|]].
destruct(call_none _ _ _ _ R1)as(b2&ls2&rt2&v2&z2&_&_& ->);reflexivity. }
destruct Im as(Pa&Im&Lm);clear Guard Wa.
assert(Pc:c<=10).
{ rewrite YaO in Wc;cbn[work_layer]in Wc;injection Wc as<-;vm_compute;discriminate. }
destruct(YF2 _ _ _ _ Next)as(iv&Vi& ->).
assert(Ei:iv=ValWord(i+n2w 1)%w).
{ cbn[eval extra.OPT_MMAP]in Vi;unfold Ya in Ii1;rewrite Lm,Ii1 in Vi;cbn in Vi;rewrite !(proj1 WORD_ADD_0)in Vi;injection Vi as<-;reflexivity. }
subst iv.
change(room(YcX s(set_var(strlit "i")(ValWord(i+n2w 1)%w)m)name))with(room m).
split;[|split;[exact(YOC X Y u m(YcX s(set_var(strlit "i")(ValWord(i+n2w 1)%w)m)name)hp0 acc R out eq_refl eq_refl Im)|]].
- steps;lia.
- unfold Ya in*;repeat split;apply YcJ;try congruence;unfold Ya;first[apply YnZ|rewrite Yke by congruence;rewrite Lm;assumption].
Qed.
End QdVi.
Module QdVj.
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
Import QN QT QU Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QG.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qao Qay Qa8 QiF Qa7 Qap QgI QdH Q7T Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP Qek.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QcJJ QwW Qek Qd0 QcJN.
Import Qe4 Qbn Qa8 Qao QbM Qay Qcz Qcg Q83 QdVU QiA QnC.
Import QaP QcJN QcJc QdVg.
Import QdVi Qj2.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YQ1.
Local Abbreviation root:=QG.entry_call.
  Definition round_fee:N:=Eval vm_compute in Yl6y+(Yl6p+100)+100.
Print round_fee.
Import IRSeedRate.
Definition Yl71:=with_price(with_price ensure_lookup(strlit "add_storage_read")(Some read_cost))(strlit "add_touched_account")(Some touch_cost).
Lemma Yl72 {F} p k:Ym4 ensure_lookup 2(Yh p)=Some k ->@Yb1 F YA(Yh p)k.
Proof. exact(YaIV _ 2 ensure_lookup_sound _ _). Qed.
Lemma Yl73 {F}:@Ydq F Yl71.
Proof.
unfold Yl71;apply with_price_sound;[apply with_price_sound;[exact ensure_lookup_sound|]|];intros n[= <-].
- replace(body_of(strlit "add_storage_read"))with(Yh guestFn_add_storage_read)by(vm_compute;reflexivity);apply Yl72;vm_compute;reflexivity.
- replace(body_of(strlit "add_touched_account"))with(Yh guestFn_add_touched_account)by(vm_compute;reflexivity);apply Yl72;vm_compute;reflexivity.
Qed.
Definition Yl74:N:=Eval vm_compute in N.max(match Ym4 Yl71 1(Yl6z(strlit "sr")(strlit "s")(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]])with Some n=>n|None=>0 end) (match Ym4 Yl71 1(Yl6z(strlit "ar")(strlit "s2")(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))])with Some n=>n|None=>0 end).
Print Yl74.
Definition loops_cost(n:N):N:=Yl74+10+(round_fee+10)*n.
Lemma loop_paid {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r src name f args q:name<>src ->name<>strlit "i" ->src<>strlit "i" ->name<>strlit "cap" ->YaB u hpr r ->(forall b n,YV r b n ->X b n) ->ordinary_with_bytes(Yl6z src name f args)=true ->Ym4 Yl71 1(Yl6z src name f args)=Some q ->q<=Yl74 ->YA(record_loop src name f args)<=10 -> (forall s t key val k,reached root start(Call(Some(None,None))f args)s ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)name=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg(Yaw r)(YV r)key ->evaluate(Call(Some(None,None))f args,s)=(None,t) ->source_work YA(Call(Some(None,None))f args)s=Some k ->k+YQ1*room t<=(Yl6p+100)+YQ1*room s/\cataloging X Y u hp0 acc R out t) ->forall s t cap k o,reached root start(record_loop src name f args)s ->cataloging X Y u hp0 acc R out s ->Ya s src(Yo r) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "cap")cap ->w2n cap<=3932157 ->evaluate(record_loop src name f args,s)=(o,t) ->o<>Some TimeOut ->source_work YA(record_loop src name f args)s=Some k ->k+(match o with None=>YQ1*room t|_=>0 end)<=loops_cost(w2n cap)+YQ1*room s.
Proof.
intros N1 N2 N3 N4 Ready Sub Ord Qt Ql St Step s t cap k o Root Inv T Ii Cc Le Run Nt Wk.
set(I:=fun(z:state 64 F)n=>reached root start(record_loop src name f args)z/\cataloging X Y u hp0 acc R out z/\Ya z src(Yo r) /\Ya z(strlit "cap")cap/\ exists i:word 64,Ya z(strlit "i")i/\w2n i<=w2n cap/\n=w2n cap-w2n i).
change(record_loop src name f args)with(While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))(Yl6z src name f args))in Run,Wk,St.
refine(N.le_trans _ _ _(Yl6v YQ1 _ _ I round_fee Yl74 _(w2n cap)s _ o t k Run Nt Wk)_).
- clear s t k o Root Inv T Ii Cc Run Nt Wk;intros s n v o t k(Root&Inv&T&Cc&i&Ii&Li& ->)G Nz Ck Run Nt Wk.
assert(Rb:reached root start(Yl6z src name f args)(dec_clock s)).
{ eapply reached_child;[exact Root|exact(while_body_run _ _ _ _ G Nz ltac:(lia))]. }
split;[|split;[|split]].
+refine(N.le_trans _ _ _(YaIV _ 1 Yl73 _ _ Qt(dec_clock s)o t k(proj1 Inv)Run Nt Wk)Ql).
+intros ->;exact(YfU _ Ord _ _ _ Run).
+intros ->;exact(YfU _ Ord _ _ _ Run).
+intros ->.
destruct(Yl70 X Y root start u hp0 hpr acc R out r src name f args YQ1(Yl6p+100)N1 N2 N3 N4 Ready Sub Step(dec_clock s)t i cap k Rb(YOC X Y u s(dec_clock s)hp0 acc R out eq_refl eq_refl Inv)T Ii Cc Run Wk)as(P&I2&T2&Ii2&Cc2).
split;[exact P|].
assert(Lt:w2n i<w2n cap).
{ refine(YkLG s(strlit "i")(Var Local(strlit "cap"))(w2n i)cap v _ Cc _ _ G Nz);[unfold Ya;rewrite n2w_w2n;exact Ii|change(2^63)with 9223372036854775808;lia..]. }
assert(Ei:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt cap);apply QcJp.step_word;match goal with|-_< ?h=>change h with 9223372036854775808 end;lia. }
exists(w2n cap-(w2n i+1));split;[lia|].
split;[eapply reached_child;[exact Root|eapply while_next_run;[exact G|exact Nz|exact Ck|exact Run|left;reflexivity]]|].
split;[exact I2|split;[exact T2|split;[exact Cc2|exists(i+n2w 1)%w;split;[exact Ii2|rewrite Ei;split;[lia|reflexivity]]]]].
- split;[exact Root|split;[exact Inv|split;[exact T|split;[exact Cc|exists(n2w 0);split;[exact Ii|change(w2n(n2w 0:word 64))with 0;split;lia]]]]].
- unfold loops_cost;apply N.add_le_mono_r;revert St;generalize(YA(While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))(Yl6z src name f args)));intros a St;nia.
Qed.
Local Abbreviation sourceBase:=2701131776.
Lemma Yl75 {F}(X Y:word 64->N->Prop)(start u s t:state 64 F)hp0 acc R out owns key val k: (forall b n,owns b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg 52 owns key ->reached root start(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]])s ->evaluate(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]],s)=(None,t) ->source_work YA(Call(Some(None,None))(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]])s=Some k ->k+YQ1*room t<=(Yl6p+100)+YQ1*room s/\cataloging X Y u hp0 acc R out t.
Proof.
intros Sub Ms Bs Inv L Own Root Run Wk;split;[|exact(Yhw8 X Y start u s t hp0 acc R out 52 owns key val ltac:(lia)Sub Ms Bs Inv L Own Root Run)].
pose proof Inv as(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&Wc) &Same).
destruct(Yht9(fun b n=>X b n/\Y b n)52 owns key 0 20 Own ltac:(lia)Sub)as(FitK&QK).
assert(K0:byte_offset key 0=key)by(apply word_eq_w2n;rewrite YA7;[lia|pose proof(w2n_lt key);lia]).
rewrite K0 in FitK,QK.
destruct(Yl6t _ _ _ _ _ Run Wk)as(vs&b&ls&rt&v&z&j&Args&Look&Body&J& -> & ->).
assert(Ck0:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
pose proof(reached_child _ _ _ _ _ _ Root(called_run _ _ _ _ _ _ rt(ex_intro _ vs(conj Args(conj Look Ck0)))))as Rb.
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_storage_read")=Some([(strlit "addr",One);(strlit "slot",One)],(Yh guestFn_add_storage_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eb El _;subst b ls|discriminate Look].
rewrite ?(proj1 WORD_ADD_0)in Body,J;rewrite ?(proj1 WORD_ADD_0)in Rb.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
assert(Wen:YA3 X Y en hp acc rows R Q parts records zones)by exact(Yht1 X Y s en hp acc rows R Q parts records zones eq_refl Wc).
pose proof(read_paid X Y start en z hp acc rows R out Q parts records zones key(byte_offset key 20)v j Ms Bs Rb Ren Wen eq_refl eq_refl QK FitK Body J)as P.
change(room en)with(room s)in P;change(room(set_locals(locals s)z))with(room z);steps;lia.
Qed.
Lemma Yl76 {F}(X Y:word 64->N->Prop)(start u s t:state 64 F)hp0 acc R out owns key val k: (forall b n,owns b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->cataloging X Y u hp0 acc R out s ->FLOOKUP(locals s)(strlit "s2")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;val]) ->Ycg 20 owns key ->reached root start(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))])s ->evaluate(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))],s)=(None,t) ->source_work YA(Call(Some(None,None))(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))])s=Some k ->k+YQ1*room t<=(Yl6p+100)+YQ1*room s/\cataloging X Y u hp0 acc R out t.
Proof.
intros Sub Ms Bs Inv L Own Root Run Wk;split;[|exact(Yhw9 X Y start u s t hp0 acc R out 20 owns key val ltac:(lia)Sub Ms Bs Inv L Own Root Run)].
pose proof Inv as(M&D& (hp&rows&Q&parts&records&zones&Le&Rd&Wc) &Same).
destruct(Yl6t _ _ _ _ _ Run Wk)as(vs&b&ls&rt&v&z&j&Args&Look&Body&J& -> & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite L in Args;cbn in Args.
injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "add_touched_account")=Some([(strlit "addr",One)],(Yh guestFn_add_touched_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as Eb El _;subst b ls|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ren:Yqa X en hp acc rows R out Q)by exact(YLV X s en hp acc rows R out Q eq_refl Rd).
pose proof(Yl6u X Y en z hp acc rows R out Q key v j Ren M eq_refl Body J)as P.
change(room en)with(room s)in P;change(room(set_locals(locals s)z))with(room z);steps;lia.
Qed.
Theorem Yl77 {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r:YaB u hpr r ->Yaw r=52 ->(forall b n,YV r b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->forall s t cap k o,reached root start QcJN.read_loop s ->cataloging X Y u hp0 acc R out s ->Ya s(strlit "sr")(Yo r) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "cap")cap ->w2n cap<=3932157 ->evaluate(QcJN.read_loop,s)=(o,t) ->o<>Some TimeOut ->source_work YA QcJN.read_loop s=Some k ->k+(match o with None=>YQ1*room t|_=>0 end)<=loops_cost(w2n cap)+YQ1*room s.
Proof.
intros Ready Size Sub Ms Bs.
refine(loop_paid X Y start u hp0 hpr acc R out r(strlit "sr")(strlit "s")(strlit "add_storage_read")[RField 1(Var Local(strlit "s"));Op asm.Add[RField 1(Var Local(strlit "s"));Const(n2w 20)]]_ _ _ _ _ Ready(fun b n H=>proj1(Sub b n H))eq_refl _ _ _ _); [discriminate|discriminate|discriminate|discriminate|vm_compute;reflexivity|vm_compute;discriminate|vm_compute;discriminate|].
intros s t key val k Rx Ix L Own Run Wk;rewrite Size in Own;exact(Yl75 X Y start u s t hp0 acc R out _ key val k Sub Ms Bs Ix L Own Rx Run Wk).
Qed.
Theorem Yl78 {F}(X Y:word 64->N->Prop)(start u:state 64 F)hp0 hpr acc R out r:YaB u hpr r ->Yaw r=20 ->(forall b n,YV r b n ->X b n/\Y b n) ->mapped start ->base_addr start=n2w sourceBase ->forall s t cap k o,reached root start QcJN.touched_loop s ->cataloging X Y u hp0 acc R out s ->Ya s(strlit "ar")(Yo r) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "cap")cap ->w2n cap<=3932157 ->evaluate(QcJN.touched_loop,s)=(o,t) ->o<>Some TimeOut ->source_work YA QcJN.touched_loop s=Some k ->k+(match o with None=>YQ1*room t|_=>0 end)<=loops_cost(w2n cap)+YQ1*room s.
Proof.
intros Ready Size Sub Ms Bs.
refine(loop_paid X Y start u hp0 hpr acc R out r(strlit "ar")(strlit "s2")(strlit "add_touched_account")[RField 1(Var Local(strlit "s2"))]_ _ _ _ _ Ready(fun b n H=>proj1(Sub b n H))eq_refl _ _ _ _); [discriminate|discriminate|discriminate|discriminate|vm_compute;reflexivity|vm_compute;discriminate|vm_compute;discriminate|].
intros s t key val k Rx Ix L Own Run Wk;rewrite Size in Own;exact(Yl76 X Y start u s t hp0 acc R out _ key val k Sub Ms Bs Ix L Own Rx Run Wk).
Qed.
End QdVj.
Module QdVk.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds.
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
Import QN QT QU Qaa Qbe Qf0 QZ Qag Qad QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qkk QG.
Import QN QT QU QZ Qaa Qad QQ Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qao Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QDu QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb Qox QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QeS QwW QcJN.
Import QZ7 Qau.
Import QcJQ.
Import QcJU Qab Qad.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QcJc QH7 Qag QJ.
Import QrN Qrl QcJe QcJf QnR QcJk QcJl QcJn QcJp QcJw Qn0 Qao Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdO QdId QdIe QdIf.
Local Definition sourceBase:N:=2701131776.
Import QdIg QdJV QdUt QdUz QdVK QcC QdVT Qao QbM Qcz Qcg QdVg QdVi QdVj.
Local Opaque YQ1 evaluate Yi source_work.
Local Abbreviation read_loop:=QcJN.read_loop.
Local Abbreviation touched_loop:=QcJN.touched_loop.
  Definition Yl79:N:=Eval vm_compute in loops_cost 1966078+loops_cost 0+Yl6l/bytes*251658241+251658241+100.
Print Yl79.
Lemma Yl7A:loops_cost 1966078+loops_cost 0+YQ1*251658241+100=Yl79.
Proof. vm_compute;reflexivity. Qed.
Lemma Yl7B {F} p q(s:state 64 F)C a b: (forall o t k,evaluate(p,s)=(o,t) ->o<>Some TimeOut ->source_work YA p s=Some k ->k+(match o with None=>C*room t|_=>0 end)<=a+C*room s) -> (forall u,evaluate(p,s)=(None,u) ->Ybq u q(b+C*room u)) ->Ybq s(Seq p q)(1+(a+b)+C*room s).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ eq_refl Nt J)as X;cbv beta iota in X;injection W as<-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(Yaz YA q u)as[h Hq];rewrite Hq in W.
pose proof(P _ _ _ eq_refl ltac:(discriminate)J)as X;pose proof(Q u eq_refl _ _ _ E Nt Hq)as Y.
injection W as<-;change(1+(j+h)<=1+(a+b)+C*room s);cbv beta iota in X;lia.
Qed.
Lemma Yl7C {F}(s:state 64 F)hp r:YaB s hp r ->w2n(Yo r)+88<=w2n hp.
Proof.
intro I;pose proof(YaQ s hp r I)as(_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_);unfold Qat.table_stride in*;lia.
Qed.
Theorem Yl7D {F}(T:N)(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Yqa X en hp acc rows R out Q ->YA3 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yo r8) ->Yl en bs 24=Word(Yo r24) ->YaB en hp r8 ->YaB en hp r24 ->Yaw r8=20 ->Yaw r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->Yl en(Yo r8)24=Word c8 ->w2n c8<=scan_limit ->Yl en(Yo r24)24=Word c24 ->w2n c24<=scan_limit ->w2n c8+w2n c24<=1966078 -> (forall s,cataloging X Y en hp acc R out s ->Ybq s list_tail T) ->Ybq en listbody(Yl79+T).
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24 Joint Tail.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJx.YhyD in*;unfold QcJx.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
assert(Roof:room en<=251658241).
{ destruct(Yl6m X en hp acc rows R out Q Rd)as(Hp&Lim&_).
assert(Seg8:YV r8(Yo r8)88)by(unfold YV,YIi,Yr5;auto 6).
pose proof(proj1 I8)as Low;pose proof(proj1(proj2(proj1 Rd)))as _;pose proof(Yl7C en hp r8 I8)as High.
rewrite(Ytr en hp Hp Lim);change(w2n Yy)with 2952790016;change(2701131776<=w2n(Yo r8))in Low;lia. }
eapply limit_cast.
apply YQx;intros sr E1.
pose proof(QcJx.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yo r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJx.one_shape _ _ _ E1)))as At1.
apply YQx;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJx.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yl en(Yo r24)24)=ValWord c24);refine(Yhup _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply YQx;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Rm3:room s3=room en)by reflexivity.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YOC X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yo r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply(limit_cast s3 _(1+(loops_cost(w2n c24)+(20+loops_cost(w2n c8)+T))+YQ1*room s3)(1+(loops_cost(w2n c24)+(20+loops_cost(w2n c8)+T))+YQ1*251658241));[|rewrite Rm3;apply N.add_le_mono_l,N.mul_le_mono_l;exact Roof].
apply(Yl7B _ _ s3 YQ1(loops_cost(w2n c24))(20+loops_cost(w2n c8)+T)); [intros o t k Rn Nt Wk;exact(Yl77 X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 t c24 k o(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 I3 P3 L24 Rn Nt Wk)|intros s4 Lp1].
pose proof(YhwA X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJx.YhyC in*;eapply limit_cast;[apply YQx;intros ar E5|].
pose proof(QcJx.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yo r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJx.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yl s4(Yo r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yo r8)88)by(unfold YV,YIi,Yr5;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Rm5:room s5=room s4)by reflexivity.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YOC X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yo r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yl s5(Yo r8)24=Word c8)by exact Head.
clearbody s5;apply Yr1;[apply YkMJ|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Yr1;[apply YkMJ|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YF2 _ _ _ _ A6)as(c6&E6& ->);destruct(YF2 _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yhup _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Rm7:room s7=room s4)by exact Rm5.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YOC X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yo r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Yr1 with(a:=loops_cost(w2n c8)+YQ1*room s4)(b:=T);[|intros s8 Lp2].
{ intros o t k Rn Nt Wk;pose proof(Yl78 X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 t c8 k o(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 I7 P7 L8 Rn Nt Wk)as P;rewrite Rm7 in P;lia. }
pose proof(YhwB X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkMI;exact(Tail s8 Cat8).
- repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end.
repeat match goal with|-context[operand_steps ?p]=>let n:=eval vm_compute in(operand_steps p)in change(operand_steps p)with n end.
lia.
- repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end.
repeat match goal with|-context[operand_steps ?p]=>let n:=eval vm_compute in(operand_steps p)in change(operand_steps p)with n end.
rewrite<-Yl7A;unfold loops_cost;clear -Joint;revert Joint;generalize(w2n c8)(w2n c24)round_fee Yl74(YQ1*251658241);intros a b x y z J.
assert((x+10)*b+(x+10)*a<=(x+10)*1966078)by nia;lia.
Qed.
End QdVk.
Module QdVl.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdJW QdUt QdUv QdUw QdUx QdUy QdIk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->a<=1340000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_base+account_rate*(Yct+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,compact_account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS OqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Lemma Yl7E a b k:counted YkTg 301000(panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)])k ->k<=2000000000000000.
Proof.
intros(F&L&B);unfold QcJf.few,QcJf.rows_cap,YkTg,YkTd,YgD in*.
destruct F as[F|F];[|specialize(B F)];lia.
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop): (forall k,k<=account_base+account_rate*(Yct+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,compact_account_out d v k ->kr v w' k) ->goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try match goal with H:counted YkTg 301000(panSem.RStruct[_;_])_|- _=>pose proof(Yl7E _ _ _ H)end.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YOm _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Yct/\w2n st9+1<=w2n p<=Yct+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Yct in*;lia);lia]);assert(Ha:a<=630000000000+list_rate*(w2n p-w2n st9)+301000*w2n cnt/\(half<=w2n cnt ->a<=630000000000+list_rate*(w2n p-w2n st9)) /\QcJf.few cnt)by(plain;split;[numerals;lia|split;[let z:=fresh in intro z;numerals;lia|assumption]]);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt) (Ha&Hz&Hf);unfold QcJf.few,QcJf.rows_cap in Hf.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Oq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 1260000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=1340000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdVl.
Module QdVm.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdIk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:= [(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q); (strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=Yct+60 ->w2n cs0=w2n r+9 ->a<=h -> (forall k,k<=h+item_rate*(Yct+200) ->kx k) -> (forall j cs w1 w' k,w2n r+9<=w2n cs<=Yct+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=Yct+100/\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold Yct in*;lia|split;[change(w2n(n2w 0:word 64))with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Jc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,Yct in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite(add_one j)by(unfold wrap,Yct in*;lia);lia|numerals;lia]]].
+apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,Yct in*;lia).
destruct(QcJf.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End QdVm.
Module QdVn.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdVm QdIk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Lemma sorted_items k p n kd tm:k<=sort_by[p;ValWord n;ValWord(n2w 40);kd;tm] ->k<=60000+300000*w2n n/\(half<=w2n n ->k<=1000).
Proof.
intro S;destruct(sort_by_forty p n kd tm)as(A&B);split;[lia|intro Big;pose proof(B Big)as C].
lia.
Qed.
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200)+10000000000000000 ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+10000000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+repeat first[match goal with|- get_spec _ _ _ _=>unfold get_spec;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in*.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(sorted_items _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _/\_|- _=>destruct S as(Sa&Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
*sums;unfold Yct in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=Yct+41)by(sums;unfold Yct in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdVn.
Module QdVo.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdVm QdVn QdIk QdIl.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=20000.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h -> (forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) -> (forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=read_limit/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in*;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,YkMX,get_price,read_limit in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,YkMX,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,read_limit in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200-w2n p) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold Yct in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200-w2n p) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200-w2n p) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+3000-w2n p) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdVo.
Module QdVp.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdVm QdVn QdVo QdIk.
Open Scope N_scope.
Definition compact_account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<Yct/\1<=w2n c/\w2n d+w2n c<=Yct+50/\k<=120000000000000+account_rate*w2n c|_=>False end.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(15?=40)=Lt)|exact(eq_refl:(15?=32)=Lt)|exact(eq_refl:(15?=24)=Lt)|exact(eq_refl:(15?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<Yct ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=Yct+9 ->inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=Yct+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold Yct in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold Yct in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold Yct in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold compact_account_out;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<Yct,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YhwG p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qds.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YhwG];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
  Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Yct+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>assert(HP:w2n st9+1<=w2n np<=Yct+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
  Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->w2n p+9<=w2n q<=Yct+50 ->a<=93000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_base+account_rate*(Yct+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,compact_account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Yct+9|- _=>let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
  Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->w2n p+9<=w2n q<=Yct+50 ->a<=54000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_base+account_rate*(Yct+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,compact_account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
stage 67000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 80000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 93000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdVp.
Module QdVq.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo QcJp QcJq QcJv.
Import finite_map alist.
Import QcJn QcJp QcJw QdUu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Import QdIf QdJV QdVp.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(Yct+10000-w2n(YBH vs+n2w 9)%w) ->kx k) /\forall v w' k,compact_account_out(YBH vs)v k ->kr v w' k.
Definition outer_sort_cost:N:=4852995536578124.
Lemma outer_sort_literal:QcJm.far_sort=outer_sort_cost.
Proof. reflexivity. Qed.
Definition account_turn:N:=123000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdIf.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- YkMO _ _ _ _=>unfold YkMO;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with|- Yhxq _ _ _ _=>unfold Yhxq;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec,YBH;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w k) ->goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ inside(YgM w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
pose proof(YhxW _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:Yhxp _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YhxV in R;pose proof(YhxU _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
pose proof(Yhxs _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite Yhxu in R;pose proof(Yhxr _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Definition pair_limit:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h -> (forall k,k<=h+Yv6*(pair_limit+1) ->kx k) -> (forall i total' w' k,k<=h+10+Yv6*pair_limit ->kn((strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\a0<=h+Yv6*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold pair_limit;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
split;[apply Hx;unfold after,Yv6,pair_limit,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=step_word i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yv6,pair_limit,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yv6,pair_limit,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,pair_limit,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yv6,get_price,pair_limit,rows_cap in*;split;lia].
+apply Hn;unfold after,Yv6,pair_limit,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*pair_limit+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h -> (forall k,k<=h+few_encode_cap ->kx k) -> (forall i p w' k,k<=h+few_encode_cap ->kn(YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 3) (YSO p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i p:word 64,l0=YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\ (p=p0 \/w2n p0<=w2n p<=Yct+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold pair_limit;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdIf.count_table,list_table,YSO,Yoj;reduce.
assert(Gap:w2n p-w2n p0<=Yct+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(Yct+10000-w2n(p+n2w 9)%w)<=Yct+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*pair_limit)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=step_word i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:compact_account_out _ ?v _|- _=>unfold compact_account_out,YBH in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Yct in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Yct in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold Yct in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,Yct in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yv6*(pair_limit+1)+2*outer_sort_cost+10*YMd.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,outer_sort_cost,Yv6,pair_limit,rows_cap,get_price,YMd,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgM w(t+n2w 24)%w)<=pair_limit) -> (forall k,k<=few_tail_cap ->kx k) ->goes count_table 150 list_tail[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdIf.count_table,list_table;rewrite ?outer_sort_literal.
cbv beta iota zeta delta[list_tail guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgM ?v a=YgM w a,B:forall x,Ydc x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>assert(Few:w2n(YgM v(t+n2w 24)%w)<=pair_limit)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold YSO,Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
Eval vm_compute in few_tail_cap.
End QdVq.
Module QdVr.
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
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds Qg3.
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
Import QN QT QU Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW QcJN.
Import QZ7.
Import QcJQ.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QJ.
Import QrN Qrl QcJe QcJg QnR QcJm QcJl QcJn QcJo QcJp QcJw Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import IRSeedRate.
Definition list_table:Qds.specs:=[ (strlit "htab_item",Yhxq);(strlit "add_storage_read",Qg3.Ye4 read_cost); (strlit "add_touched_account",Qg3.Ye4 touch_cost)].
Lemma list_table_ok F:@Qds.specs_ok F list_table.
Proof. unfold list_table;repeat apply Qds.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply Qds.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost:N:=10+scan_rate*(scan_limit+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit -> (forall k,k<=scan_cost ->kx k) ->(forall l w' k,k<=scan_cost ->kn l w' k) -> (p=list_loop 0/\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1/\src=strlit "ar" /\name=strlit "s2") ->goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(Ye2(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
3:apply(Ye2(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i& -> &Ih&Co);unfold list_table;reduce;unfold scan_cost,scan_limit in*.
all:split;[apply Hx;unfold after,scan_rate in*;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in*;lia.
all:destruct(QcJg.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=step_word i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in*;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in*;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->Qds.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in*.
destruct(Yc8 x(strlit "i"))as[->|_];[congruence|destruct(Yc8 x(strlit "cap"))as[->|_];[congruence|destruct(Yc8 x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->w2n cap<=scan_limit ->Ybq s read_loop scan_cost.
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(Qg3.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->w2n cap<=scan_limit ->Ybq s touched_loop scan_cost.
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(Qg3.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End QdVr.
Module QdVs.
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
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds Qg3.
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
Import QN QT QU Qaa Qbe Qf0 QZ Qag QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qkk QG.
Import QN QT QU QZ Qaa QQ Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QeS QwW QcJN.
Import QZ7 Qau.
Import QcJQ.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QcJc QH7 Qag QJ.
Import QrN Qrl QcJe QcJf QcJh QnR QcJk QcJl QcJn QcJo QcJp QcJw QKR Qn0 Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdO Q0F QdId QdIe QdIf.
Local Definition sourceBase:N:=2701131776.
Import QdIg QdIi QdIj QdJV QdVq.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached list_tail s(Yh guestFn_bal_encode_account)en ->returned_at(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\ quick_members(Yh guestFn_bal_encode_account)en/\ quick_gets(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcW s hp tab segs recs zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(YauF _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")QdVq.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdIh.specs_ok list_tail s count_table.
Proof. intros A;refine(QdIh.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdIh.YkMS _ _ _(QdIf.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit) ->Ybq s list_tail few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(Yhso F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdIj.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgM;rewrite<-Wm;unfold Yl in Slot;rewrite Slot;exact Le.
Qed.
Import QdVr.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24: (forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Yqa X en hp acc rows R out Q ->YA3 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yo r8) ->Yl en bs 24=Word(Yo r24) ->YaB en hp r8 ->YaB en hp r24 ->Yaw r8=20 ->Yaw r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->Yl en(Yo r8)24=Word c8 ->w2n c8<=scan_limit ->Yl en(Yo r24)24=Word c24 ->w2n c24<=scan_limit ->Ybq en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJx.YhyD in*;unfold QcJx.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply YkMK.
apply YQx;intros sr E1.
pose proof(QcJx.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yo r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJx.one_shape _ _ _ E1)))as At1.
apply YQx;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJx.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yl en(Yo r24)24)=ValWord c24);refine(Yhup _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply YQx;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YOC X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yo r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Yr1;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YhwA X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJx.YhyC in*;apply YQx;intros ar E5.
pose proof(QcJx.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yo r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJx.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yl s4(Yo r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yo r8)88)by(unfold YV,YIi,Yr5;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YOC X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yo r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yl s5(Yo r8)24=Word c8)by exact Head.
clearbody s5;apply Yr1;[apply YkMJ|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Yr1;[apply YkMJ|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YF2 _ _ _ _ A6)as(c6&E6& ->);destruct(YF2 _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yhup _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YOC X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yo r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Yr1;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YhwB X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkMI;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End QdVs.
Module QdVt.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QcJn QcJo QcJp QcJq QcJv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Import QcJw QdJV QdJW QdUt QdVl QdUz QdIj QdVs QdVK.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdIj.body_ok list_tail s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(proj1(Cap u R)) (proj1(proj2(Cap u R))) (proj2(proj2(Cap u R))))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdVt.
Module QdVu.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QJ QN QT QbY QZ Qab Qh5 Qas QET QaM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qow QOD QZ QaQ Qha Qef.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qqh QJ QN Qat.
Import HostMemory.
Import Qat Qa9 QZ QaQ QaM QJ Qab QvP Qh5 QyK.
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
Import QZ QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat QaJ Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QdPv QPV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXS.
  Theorem pair_entries {F}(s u:state 64 F)hp h0 r q:Ybl s hp r ->Ybl u h0 q ->table_stride r=24 ->table_stride q=56 ->Yau(YV q)r ->exists c d,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\Yl u(Yo q)24=panSem.Word d/\memaddrs u(Yo q+n2w 24)%w/\ w2n c+w2n d<=1966078.
Proof.
intros R Q Wr W Apart.
destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkvA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply YkvB;[exact Pr|exact Pq|].
intros x y I J;destruct(Ykv9 r x I)as(b&n&Sb& ->);destruct(Ykv9 q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Wr,W in Sum;clear -Sum Hc Hd;lia.
Qed.
End QdVu.
Module QdVv.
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
Import QbT QaP QeQ QT QN QQ Qds Qcn Qfl QcR Qej Qyl Qys QdId Qay QJ QbM QaT Qat QaE QcJI QcJM QdF0 QcJw QdIe Qcb QcJJ QdER QcC QNJ Qae Qaw Qbm.
Import QcJc QdVT QdUz QdVj QdVk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybq:=(QbT.Ybq).
Import QdIg.
  Import QdVK QdVu QdVT.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybq s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YQx _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
  Definition Yl7F(T:N):Prop:=forall X Y(en:St)hp acc R out s,cataloging X Y en hp acc R out s ->@QbT.Ybq HostMemory.HostMemory s list_tail T.
Theorem Yl7G T(Tail:Yl7F T)(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->Yk7O caller bs low arr ->Ybq(set_locals ls(dec_clock caller))listbody(Yl79+T).
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMG caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&Apart) &Unique&_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaL]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaL]))by(right;right;left;reflexivity).
inversion All as[|a r8 al rest A8 Ar];subst.
inversion Ar as[|a r16 al rest2 A16 Ar2];subst.
inversion Ar2 as[|a r24 al rest3 A24 Ar3];subst.
assert(Diff:Qat.Yo r8<>Qat.Yo r24).
{ inversion Unique as[|x xs N U];intro Eq;apply N;right;left;exact(eq_sym Eq). }
assert(M8:List.In r8(r8::r16::r24::rest3))by(left;reflexivity).
assert(M24:List.In r24(r8::r16::r24::rest3))by(right;right;left;reflexivity).
pose proof(proj1(Fresh _ M8))as I8;pose proof(proj1(Fresh _ M24))as I24.
pose proof(YaQ caller hq r8 I8)as Re8.
pose proof(YaQ caller hq r24 I24)as Re24.
pose proof(Seg _ _ In8 A8 Re8)as X8;pose proof(Seg _ _ In24 A24 Re24)as X24.
destruct A8 as(S8&B8&R8);destruct A24 as(S24&B24&R24).
destruct(pair_entries caller caller hq hq r8 r24 Re8 Re24 R8 R24(Apart _ _ M8 M24 Diff))as(u&v&Cu&_&Cv&_&J).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qat.Yo r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qat.Yo r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(Yl7D T X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24 Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_ _(fun s=>Tail X Y en hq acc R out s)).
- exact(YLV X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yht1 X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
- rewrite(proj2 K8)in Cu;rewrite(proj2 K24)in Cv;injection Cu as ->;injection Cv as ->;exact J.
Qed.
Lemma Yl7H:dead_cost listbody<=Yl79.
Proof. vm_compute;discriminate. Qed.
Theorem access_list_scanned T:Yl7F T ->phase_ok AccessList(Yl79+T).
Proof.
intro Tail.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA Yei)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)(N.le_trans _ _ _ Yl7H(N.le_add_r _ _))). }
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);refine(N.le_trans _ Yl79 _ _(N.le_add_r _ _));vm_compute;discriminate. }
destruct(YkMH start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdGC.YkBt input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(Yl7G T Tail start caller ls bs bo arr pl rows n cell low M(Yaa _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
Definition Yl7I:N:=Eval vm_compute in Yl79+few_tail_cap.
Print Yl7I.
End QdVv.
Module QdVw.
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
Import QN QT QU Qbe Qf0 QaZ QZ Qad QaQ Qau QZ7.
Import alignment.
Import Qat Qfu Qa9 Qiy Qkk QgU QaL QG.
Import Qks QN QT QU QZ Qad QQ Qab QgM Qjy QJ QaQ Qau Qvg QZU QFU Q0c QZ7.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QZU Qvg QgU.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ Qav QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QaEN QaEO QbX QtM QaM QaH QfF Qqb QtK QsF QeN.
Import list.
Import QdV8 QdJV QdVH QdVJ.
Import QdO QG Qat QCf QAW QQ QcJM QcJI QwW Qvg QFU QtM QcJO QsF Qks QZ7 Qau QcJP QcJQ QcJR Qd0 QcJU Qab Qad.
Import QcJW Q4b Qjy QcJX QcJY QcJZ QcJa Qav QT.
Import Qbs QcJb QdV6 QdV7 QdV3 QdV1 QdUt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import Qvg QFU QtM QcJO QsF Qks QZ7 Qau.
Import QcJP QcJQ QcJR Qd0.
Import QcJU Qab Qad.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Ltac member:=apply YhuM;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import QdV4 QdV5 QdV3 QdVI QdVJ QdVH.
Import Q0F QcJa QcJb QcJR QcJW.
Definition slot_limit:N:=5242877.
Definition code_limit:N:=123032918.
Definition small_account {F}(t:state 64 F)(l:word 64):Prop:=exists sc cl n c,Yl t l 0=Word sc/\Yl t sc 24=Word c/\w2n c<=slot_limit/\ Yl t l 32=Word cl/\Yl t cl 8=Word n/\w2n n<=code_limit.
Definition Yl7J {F}(u:state 64 F):Prop:=Yl5Q u/\(forall a,FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord a) ->Ya u(strlit "t")a ->forall f l t,evaluate((Yh guestFn_htab_get),u)=(Some(panSem.Return(panSem.RStruct[ValWord f;ValWord l])),t) ->l=n2w 0 \/small_account t l).
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yhuc s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(YhvI s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut].
Local Ltac u256_at:=eapply(YhvK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvg;discriminate|eapply(Yhvp s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YHS:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvZ;known).
Local Ltac add_step:=add_width.
  Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Lemma Yl7K(s:state 64 F)a kv b ls rt u:mapped s ->lookup_code(code s)(strlit "htab_get")[ValWord a;kv]=Some(b,(ls,rt)) ->reached b(set_locals ls(dec_clock s))YqM u ->u=set_locals ls(dec_clock s) /\Ya u(strlit "t")a/\exists kw,Ya u(strlit "key")kw.
Proof.
intros M Look Path;destruct(Yhus s _ _ _ _ _ M Look)as(kw& ->).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(YqM,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
assert(Te:Ya e(strlit "t")a/\Ya e(strlit "key")kw)by(split;unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(_& <-)|(q&y&C&Tail)].
- split;[reflexivity|split;[exact(proj1 Te)|exists kw;exact(proj2 Te)]].
- clearbody e;exfalso;clear Te.
let k:=eval hnf in YqM in change YqM with k in C.
inversion C;subst.
+lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _|- _=>pose proof(YaR _ _ Yl5P _(set_locals ls0(dec_clock e))_ _(proj1 Me) (YeI _ _ Yl5P _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+match type of Tail with reached ?a ?st _ _=>pose proof(YaR YYQ Yl5O Yl5P a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YI _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
Lemma Yl7L(u:state 64 F)l r:enc u ->rows l r ->records l ->small_account u l.
Proof.
intros E Hr Rl;pose proof E as(M&_).
destruct(Yhtz X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 u E)as(h&Hh&Cat).
pose proof Cat as(_&_&_&_&_&Al).
destruct(catalog_lists _ _ _ _ _ Al l Rl CodeList)as(cl&b&n&cap&Cell&V&Le&Pos&Pw&_&Lb&_&Cl&Cb).
pose proof V as(V0&V1&_).
destruct Cb as(p&m&Z&L1&L2);pose proof(catalog_limit _ _ _ _ _ Al l CodeList p m Rl Z)as Lim.
pose proof(proj1(proj1(proj1(proj1 Rd)))l r Hr)as(_&_& (B32&Row&_&Own) &_).
rewrite<-B32 in Own.
destruct(Yhty s1 hp R out records zones M1 u r _ E Row(fun c k=>YhtN X Y s1 hp acc rows R out Q parts records zones Rd Wc l r c k Hr)Own)as((Rdy&_) &_).
destruct(YhyF u hp r M Rdy)as(pos& (_&Slot) &Count).
pose proof(Yhux s1 hp R out records zones u h E Hh)as(_&Top).
exists(Yo r),cl,(n2w n),pos.
split;[rewrite(QcJW.record_words X Y s1 hp acc rows R out Q parts records zones Rd Wc l u 0 E Rl ltac:(lia));exact(row_word X s1 hp acc rows R out Q Rd l r Hr)|].
split;[exact Slot|split;[refine(N.le_trans _ _ _ Count(QMv.YkNA _ _));pose proof Rdy as(_&Wa&Wb&_);first[exact Wa|exact Wb|lia]|]].
split;[exact Cell|split;[exact V1|]].
assert(Down:w2n(n2w n:word 64)<=n)by(rewrite w2n_n2w;apply N.Div0.mod_le).
refine(N.le_trans _ _ _ Down _);clear Down.
change(YtM CodeList)with 24 in*;assert(Hl:w2n Yy<=2952790016)by(vm_compute;discriminate);unfold code_limit in*;lia.
Qed.
Lemma Yl7M(s:state 64 F):enc s ->exists ks ns ord half,accounts_at s hp acc(YtK rows R(YzK X Q))(YAc rows)ks ns ord half.
Proof.
intros E;pose proof E as(M&B&_).
pose proof(proj1(proj2 Rd))as(_&Base&AS);pose proof AS as AS0.
destruct(YGp _ _ _ _ _ AS0)as(ks&ns&ord&half&At).
pose proof Wc as(Cat&_);pose proof Cat as(_&_&_&_&Ix&_).
assert(Same:forall c k a,Yr5 acc ks ns ord(2*half)24 c k ->YD c k a ->memory s a=memory s1 a).
{ intros c k a Seg C;refine(kept_region s1 hp R out records zones s c k a E _ _ C).
- refine(YhtK X Y s1 hp acc rows R out Q parts records zones Rd Wc c k(or_introl _)).
exact(YhtE s1 hp acc parts _ _ _ ks ns ord half c k Ix At Seg).
- exact(proj1(proj2(proj2(YeM4 s1 hp acc _ _ ks ns ord half Base At c k Seg)))). }
assert(Sep:Yxb(YtK rows R(YzK X Q))acc 24 ks ns ord(2*half)).
{ destruct At as[(_&_&_&_&_&_&_&_&Sep)|(p&x&Sep&_)];exact Sep. }
pose proof(Y9j s1 s hp hp acc _ _ _ _ ks ns ord half At ltac:(lia)(Yhtt s1 hp R out records zones M1 s E)B Same Sep(fun v H=>H))as At'.
exists ks,ns,ord,half;exact At'.
Qed.
Lemma Yl7N(u:state 64 F)kw:enc u ->Ya u(strlit "key")kw ->Ya u(strlit "t")acc ->forall f l t,evaluate(YqM,u)=(Some(panSem.Return(panSem.RStruct[ValWord f;ValWord l])),t) ->l=n2w 0 \/small_account t l.
Proof.
intros E K T f l t Run.
destruct(Yhu1 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 u t kw f l E T K Run)as(Fr& [(_& ->)|(_& (r&Hr) &_&Rl)]);[left;reflexivity|right].
destruct(Yl7L u l r E Hr Rl)as(sc&cl&n&c&A).
pose proof(f_equal(@memory _ _)Fr)as Me;change(memory t=memory u)in Me.
exists sc,cl,n,c;unfold Yl in*;rewrite Me;exact A.
Qed.
Lemma Yl7O(u:state 64 F):enc u ->Ya u(strlit "t")acc ->Yl5Q u.
Proof.
intros E T v t k Run W;pose proof E as(M&_).
pose proof(Yl7M u E)as(ks&ns&ord&half&At).
assert(D:exists nodes root live tag,Yan u acc 0(n2w 20) /\Yan u acc 40 nodes/\Yan u acc 56 root/\ (root<>n2w 0 ->YpQ u nodes(n2w 20*n2w 8)%w live tag/\live root)).
{ destruct At as[(Lay&Head&Empty&_)|(pos&next&_& ((Lay&_) &root&live&tag& (Index&_) &_) &_)].
- exists ns,(n2w 0),(fun _=>False),(fun x=>x);split;[apply Lay|split;[apply Lay|split;[|intro Z;contradiction]]].
split;[|exact Empty].
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Lay))))))))))as(D48&_).
assert(D64:memaddrs u(acc+n2w 64)%w)by(first[exact(proj1(Head 64 _ ltac:(auto)))|exact(proj1(Head 64(n2w 1)ltac:(auto 6)))|exact(proj1(Head 64(n2w 0)ltac:(auto 6)))]).
rewrite(proj2 M)in D48,D64|- *;exact(QdKT.YkbL acc D48 D64).
- destruct Index as(_&_&Len&_&Nodes&_&Root& (Tree&Top&_) &_);exists ns,root,live,tag.
split;[exact Len|split;[exact Nodes|split;[exact Root|intros _;exact(conj Tree Top)]]]. }
destruct D as(nodes&root&live&tag&S0&S40&S56&Tree).
destruct(QdUs.Yl4u 20 root ltac:(auto))as(p&Price&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(QdUs.Yl4t u t _ nodes root live tag 20 _ k p M T S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price Run W).
Qed.
Lemma get_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J E(strlit "htab_get")[Var Local x;a].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as<-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_) &_).
split.
- refine(Yl5S s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yfc s1 s hp r Row(Yhtt s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(YhtN X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(Yjz s1 hp r c k Row Seg)C).
- destruct(Yl7K s _ tv b ls rt u M Look Path)as(-> &_&kw&K);intros a0 G0 T.
pose proof(YhvC X s1 hp acc rows R out Q records zones Rd s En)as Ga;change(FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord a0))in G0;rewrite Ga in G0;injection G0 as<-.
exact(Yl7N _ kw(Yhtu s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)K T).
Qed.
Lemma Yl7P E a:on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J E(strlit "htab_get")[Var Global(strlit "bal_accounts");a].
Proof.
intros s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&_);pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite(YhvC X s1 hp acc rows R out Q records zones Rd s En)in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(Yl7K s _ tv b ls rt u M Look Path)as(-> &T&kw&K).
pose proof(Yhtu s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)as E1.
split;[exact(Yl7O _ E1 T)|intros a0 G0 T1;pose proof(YhvC X s1 hp acc rows R out Q records zones Rd s En)as Ga;change(FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord a0))in G0;rewrite Ga in G0;injection G0 as<-;exact(Yl7N _ kw E1 K T1)].
Qed.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(Yl55 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(Yl56 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(Yl53 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);inside.
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J).
Lemma visit_slot E I g p J rest:withinb I E=true ->ordinary_with_bytes p=true ->Triple I p J(fun _=>True) ->withinb I J=true ->Visit I p ->excludes_site YYQ Yl5O rest=true ->Visit E(Seq(While g p)rest).
Proof.
intros Wi Flow Tp Wj V Off s S t Path.
assert(Hit:YYQ(Yh guestFn_htab_get)=true)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YI _ _ _ _ Run(proj1(proj1 S)))as M end.
pose proof(YaR _ _ Yl5P _ _ _ _(proj1 M)Off Tail)as Bad;congruence. }
pose proof(YhuZ s1 hp rows R out Q records zones d0 I E u Wi S)as Si;clear S.
remember(clock u)as fuel eqn:Hf;revert u Hf Si Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
pose proof(YhuR s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya3 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;pose proof(YfU p Flow _ _ _ Run)as Fl;destruct Alt as[->| ->];[|contradiction Fl];refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(YhuZ s1 hp rows R out Q records zones d0 I J z Wj(proj1(Tp _ _ _ Sd Run)eq_refl))end.
Qed.
Theorem Yl7Q:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(YhvJ s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhuu]).
eapply(Yl54 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(YhvM s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply Yhvd;known).
vd plus_nine.
eapply(Yl57 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);[inside|vt].
eapply(visit_slot _((strlit "sc",Stor)::with_q));[inside|inside| | | |inside].
{   dec0.
bind_with ltac:(eapply YhvB;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yhv6).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. YHS. }
{ inside. }
close. close. YHS. }
{ inside. }
{ eapply(Yl57 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);[inside|vt].
vb ltac:(apply get_on;member)ltac:(eapply YhvB;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)Yl7J YYQ Yl5O eq_refl Yl5P);inside. }
Qed.
End Encoding.
End QdVw.
Module QdVx.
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
Import QN QT Qbe Qf0 QaZ QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ Qav QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Import QdV8 QdJV QdVH QdVJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import QZ7.
Import QcJQ QcJR Qd0.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa Qav QT.
Import Qbs QcJb QdV6 QdV7 QdV3 QdV1 QdUt.
Import QdVI QdVH QdVw.
Definition tail_allow(f:funname):=(Yl5O f||bool_decide(f=strlit "htab_item"))%bool.
Lemma Yl7R:List.forallb(YaD YYQ tail_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Abbreviation good:=(@Yl7J F).
Lemma Yl7S E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs&Args&Look&_)u Reach;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yhux s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yhtu s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }
exact(Yl7Q X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 u Reach).
Qed.
Lemma Yl7T E I g p J rest:withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->Triple I p J(fun _=>True) ->withinb I J=true ->visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good I p ->visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good I rest ->visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good E(Seq(While g p)rest).
Proof.
intros A Op Ow Tp B V Vr s S t Path.
assert(Hit:YYQ(Yh guestFn_htab_get)=true)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path.
2:{ refine(Vr _ _ t Tail).
match goal with Run:evaluate(While _ _,?a)=(None,?z)|-_=>refine(proj1(YhuX s1 hp rows R out Q records zones d0 I g p(fun _=>True)Op Ow _ a z None(YhuZ s1 hp rows R out Q records zones d0 I E a A S)Run)eq_refl)end.
intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(Nm&Rt).
split;[intros Z;exact(YhuZ s1 hp rows R out Q records zones d0 I J z B(Nm Z))|exact Rt]. }
pose proof(YhuZ s1 hp rows R out Q records zones d0 I E u A S)as Si;clear S.
remember(clock u)as fuel eqn:Hf;revert u Hf Si Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
pose proof(YhuR s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya3 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;pose proof(YfU p Op _ _ _ Run)as Fl;destruct Alt as[->| ->];[|contradiction Fl];refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(YhuZ s1 hp rows R out Q records zones d0 I J z B(proj1(Tp _ _ _ Sd Run)eq_refl))end.
Qed.
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yhuc s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgM:=eapply(YhvI s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut].
Local Ltac u256_at:=eapply(YhvK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvg;discriminate|eapply(Yhvp s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YHS:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvZ;known).
Local Ltac add_step:=add_width.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(Yl56 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(Yl53 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);inside.
Local Ltac vsq T:=eapply(Yl54 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);[inside|inside|T|vt].
Theorem Yl7U:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply YhvP;first[apply Yhuu|known]).
vb ltac:(vi)ltac:(eapply YhvW;known).
vsq ltac:(eapply t_call;eapply Yhvb;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(Yl57 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yl7T _[(strlit "addrs",Keys 24)]);[inside|inside|inside| | | |].
{ bind_with ltac:(eapply YhvD;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yhv8).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv); [refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside] |refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
YHS. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YHS. }
{ inside. }
YHS. }
{ inside. }
{ vb ltac:(apply(Yl7P X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0))ltac:(eapply YhvD;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);inside. }
vb ltac:(vi)ltac:(eapply YhvP;first[apply Yhvh|known]).
eapply(Yl55 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yl5D s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YhvD;known).
bind_with ltac:(eapply(Yhw2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. YHS. }
{ inside. }
vb ltac:(apply(Yl7P X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0))ltac:(eapply YhvD;known).
vb ltac:(eapply Yl7S;[member|vm_compute;discriminate|member])ltac:(eapply(Yhw2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)good YYQ tail_allow eq_refl Yl7R);inside.
Qed.
End Tail.
End QdVx.
Module QdVy.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo QcJp QcJq QcJv.
Import finite_map alist.
Import QcJn QcJp QcJw QdUu QdVw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Import QdIf QdJV QdJW QdUt QdUy.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(Yct+10000-w2n(YBH vs+n2w 9)%w) ->kx k) /\forall v w' k,compact_account_out(YBH vs)v k ->kr v w' k.
Definition outer_sort_cost:N:=4852995536578124.
Lemma outer_sort_literal:QcJm.far_sort=outer_sort_cost.
Proof. reflexivity. Qed.
Definition account_turn:N:=1350001000000.
Definition Yl7V:N:=60000000000.
Definition Yl7W:N:=10000000000000.
Definition Yl7X(w:world)(l:word 64):Prop:=l=n2w 0 \/(w2n(YgM w(YgM w(l+n2w 0)+n2w 24))%w<=slot_limit/\w2n(YgM w(YgM w(l+n2w 32)+n2w 8))%w<=code_limit).
Definition Yl7Y(w:world)(v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word l)]=>Yl7X w l|_=>True end.
Definition Yl7Z(vs:list(panSem.v 64))(g:option(panSem.v 64)):Prop:=match vs with x::_=>g=Some x|_=>False end.
Definition Yl7a:spec:=fun vs w kx kr=>(forall k,k<=read_fee ->kx k) /\forall v w' k,k<=quick_fee ->(Yl7Z vs(wg w(strlit "bal_accounts")) ->Yl7Y w' v) ->kr v w' k.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::(strlit "htab_get",Yl7a)::QdIf.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- Yl7a _ _ _ _=>unfold Yl7a,Yl7Z;cbv beta iota| |- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- YkMO _ _ _ _=>unfold YkMO;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with|- Yl7a _ _ _ _=>unfold Yl7a,Yl7Z;cbv beta iota end|match goal with|- Yhxq _ _ _ _=>unfold Yhxq;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec,YBH;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:w2n(YgM w(t+n2w 24)%w)<=slot_limit ->a<=h -> (forall k,k<=h+400*(slot_limit+1) ->kx k) -> (forall j total' k,k<=h+10+400*(slot_limit+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w k) ->goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ w2n j<=slot_limit/\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold slot_limit;lia|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
split;[apply Hx;unfold after,slot_limit in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold slot_limit,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold slot_limit,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,slot_limit in*;lia].
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[lia|unfold after,slot_limit in*;lia]]].
+apply Hn;unfold after,slot_limit in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:w2n cnt<=code_limit ->a<=h -> (forall k,k<=h+400*(code_limit+1) ->kx k) -> (forall j total' w' k,k<=h+10+400*(code_limit+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ w2n j<=code_limit/\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[unfold code_limit;lia|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
split;[apply Hx;unfold after,code_limit in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold code_limit,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold code_limit,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,code_limit in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[lia|unfold after,code_limit in*;lia]].
+apply Hn;unfold after,code_limit in*;lia.
Qed.
Definition pair_limit:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h -> (forall k,k<=h+Yl7V*(pair_limit+1)+Yl7W ->kx k) -> (forall i total' w' k,k<=h+10+Yl7V*pair_limit ->kn((strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\a0<=h+Yl7V*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold pair_limit;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
split;[apply Hx;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=step_word i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit,quick_fee,read_fee in*;lia].
match goal with A:wg _ _=Some _,B:_ ->Yl7Y ?u(panSem.RStruct[_;panSem.Val(Word ?l)]) |-_=>assert(Sm:w2n(YgM u(YgM u(l+n2w 0)+n2w 24))%w<=slot_limit/\w2n(YgM u(YgM u(l+n2w 32)+n2w 8))%w<=code_limit)by(destruct(B A)as[Z|Z];[exfalso;subst l;match goal with D:ordinaryDomain(n2w 0+n2w 8)%w|-_=>apply YhwE in D;change(w2n(n2w 0+n2w 8:word 64)%w)with 8 in D;unfold YNL in D;lia end|exact Z])end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[exact(proj1 Sm)|lia|intros k9 Hk;apply Hx;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit,quick_fee,read_fee in*;lia|]end.
intros j t2 k9 Ck;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit,quick_fee,read_fee in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[exact(proj2 Sm)|lia|intros k8 Hk;apply Hx;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit,quick_fee,read_fee in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit,quick_fee,read_fee in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yl7W,Yl7V,quick_fee,read_fee,pair_limit,rows_cap,slot_limit,code_limit in*;split;lia].
+apply Hn;unfold after,Yl7W,Yl7V,pair_limit,rows_cap,slot_limit,code_limit in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*pair_limit+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h -> (forall k,k<=h+few_encode_cap ->kx k) -> (forall i p w' k,k<=h+few_encode_cap ->kn(YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 3) (YSO p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i p:word 64,l0=YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\ (p=p0 \/w2n p0<=w2n p<=Yct+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold pair_limit;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdIf.count_table,list_table,YSO,Yoj;reduce.
assert(Gap:w2n p-w2n p0<=Yct+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(Yct+10000-w2n(p+n2w 9)%w)<=Yct+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*pair_limit)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,list_rate,slot_rate,Yct in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=step_word i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:compact_account_out _ ?v _|- _=>unfold compact_account_out,YBH in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,list_rate,slot_rate,quick_fee,read_fee,Yct in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,list_rate,slot_rate,quick_fee,read_fee,Yct in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold Yct in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,list_rate,slot_rate,quick_fee,read_fee,Yct in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,list_rate,slot_rate,Yct in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yl7V*(pair_limit+1)+Yl7W+2*outer_sort_cost+10*YMd.
Ltac few_sums:=unfold few_tail_cap,Yl7W,few_encode_cap,after,outer_sort_cost,Yl7V,pair_limit,rows_cap,quick_fee,read_fee,YMd,account_turn,account_cap,account_base,account_rate,list_rate,slot_rate,Yct in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgM w(t+n2w 24)%w)<=pair_limit) -> (forall k,k<=few_tail_cap ->kx k) ->goes count_table 150 list_tail[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdIf.count_table,list_table;rewrite ?outer_sort_literal.
cbv beta iota zeta delta[list_tail guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgM ?v a=YgM w a,B:forall x,Ydc x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>assert(Few:w2n(YgM v(t+n2w 24)%w)<=pair_limit)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold YSO,Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
Definition low_tail_cap:=Eval vm_compute in few_tail_cap.
Print low_tail_cap.
End QdVy.
Module QdVz.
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
Import QbT QaP QeQ QU Qay QbM QT QN Qds Qg3.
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
Import QN QT QU Qbe Qf0 QZ QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QZ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX QaM QaH QfF Qqb QtK QeN.
Import list.
Import QdO Qat QCf QAW QcJM QcJI QwW QZ7 QcJQ QcJR QcJU Qab.
Import QcJW Q4b Qjy QcJX QcJY QcJZ QcJa QT.
Import QcJb QcJc QJ.
Import QrN Qrl QcJe QcJf QcJh QnR QcJk QcJl QcJn QcJo QcJp QcJw Qay QbM.
Import QdO QdIe QdIf QdIg QdIj QdJV QdJW QdUt QdUz QdVK QdVS.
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
Import QbT QaP QeQ QU QT QN Qds Qg3 Qfl Qay QJ QbM QaT Qat QZ QcJI QcJM QdF0 QcJw QdIe.
Import QcJc QdUz QdVj QdVk QdIg QdVK QdVt QdVT QdVv QdVw QdVx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Lemma Yl7b {F} X Y(u:state 64 F)hp0 acc R out s:cataloging X Y u hp0 acc R out s ->forall en,reached QcJw.list_tail s(Yh guestFn_htab_get)en ->Yl7J en.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(Yl7U X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yhtv X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
Lemma Yl7c F root(start:state 64 F):(forall en,reached root start(Yh guestFn_htab_get)en ->Yl7J en) ->QdIh.spec_ok root start(strlit "htab_get")QdVy.Yl7a.
Proof.
intros Good ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;injection D2 as -> -> ->.
pose proof(get_low F _ _ _ Eq s w vs(fun k0=>k0<=read_fee)(fun _ _ k0=>k0<=read_fee)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);destruct(Good s At)as(Quick&Small);exists w1;split;[exact Wt|apply Y;[exact(Quick _ t k E K)|]].
destruct vs as[|x[|y[|? ?]]];try discriminate Sh;unfold QdVy.Yl7Z;intros Ga.
destruct x as[[a]|?|? ?];[|discriminate Sh|discriminate Sh].
assert(Gs:FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord a))by(rewrite(proj2 W);exact Ga).
assert(Ts:Ya s(strlit "t")a)by(unfold Ya;rewrite L;vm_compute;reflexivity).
unfold QdVy.Yl7Y;match goal with|-context[match ?v with _=>_ end]=>destruct v as[|[|[[f]|?|? ?] [|[[l]|?|? ?] [|? ?]]]|];try exact I end.
all:try exact I.
destruct(Small a Gs Ts f l t E)as[Z|(sc&cl&n&c&A&B&C&P&Q&R)];[left;exact Z|right].
unfold YgM,Yl in*;rewrite<-(proj1 Wt),A,P,B,Q;exact(conj C R).
Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")QdVy.account_spec.
Lemma Yl7d X Y(u s:state 64 F)hp acc R out:cataloging X Y u hp acc R out s ->@QbT.Ybq F s list_tail QdVy.few_tail_cap.
Proof.
intros Cat;pose proof(proj1 Cat)as M;destruct(cataloged_pairs X Y u hp acc R out s Cat)as(tab&Name&pos&Slot&Le).
assert(Ok:QdIh.specs_ok list_tail s QdVy.count_table).
{ refine(QdIh.specs_cons _ _ _ _ _(Accounts s(catalog_keys X Y u hp acc R out s Cat))_).
refine(QdIh.specs_cons _ _ _ _ _(Yl7c F _ _(Yl7b X Y u hp acc R out s Cat))_).
exact(QdIh.YkMS _ _ _(QdIf.count_table_ok F)). }
destruct(Yhso F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdIj.goes_work list_tail s QdVy.count_table 150 list_tail s _ QdVy.few_tail_cap Ok(reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply QdVy.tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgM;rewrite<-Wm;unfold Yl in Slot;rewrite Slot;exact Le.
Qed.
End Priced.
Theorem Yl7e:Yl7F QdVy.few_tail_cap.
Proof. intros X Y en hp acc R out s Cat;exact(Yl7d account_ok X Y en s hp acc R out Cat). Qed.
Definition Yl7f:N:=Eval vm_compute in Yl79+QdVy.few_tail_cap.
Print Yl7f.
Theorem Yl7g:phase_ok AccessList Yl7f.
Proof. replace Yl7f with(Yl79+QdVy.few_tail_cap)by(vm_compute;reflexivity);exact(access_list_scanned _ Yl7e). Qed.
End QdVz.
Module QdW0.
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
Import QaY QT Qa8 Qn0 QbT Qao QQ QN QbA Qbx QjN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qyr QxK Qk7 QxO Qj4 QdA.
  Import Qqj QBr.
Definition Yl7h:YoP:=FEMPTY|+ (strlit "keccak256",sharp_most).
Lemma Yl7i {F}:@Ydq F(YaI Yl7h).
Proof.
intros f ps p ret price D Q.
unfold YaI,Yl7h in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|E].
- subst f;injection Q as<-;rewrite Ya6B in D;injection D as _<- _;exact(YkW8 F).
- exact(YaJw _ _ _ _ _ D Q).
Qed.
Definition Yl7j:=fold_left YvT Yaig Yl7h.
Definition Yl7k {F}:@Ydq F(YaI Yl7j):=YaiN YvT(fun m=>@Ydq F(YaI m))Yaig(fun a b H _=>YLU a b H)Yaig Yl7h(fun b H=>H)Yl7i.
Definition Yl7l:=fine_prefix 14(YaI Yl7j) (Yh guestFn_main).
Definition Yl7m:N:=304371300136730820494.
Example checked_initial:Yl7l=(Some Yl7m,Ya1o).
Proof. vm_compute;reflexivity. Qed.
Import QJ QkT QtQ Qa3c Qfl.
Local Opaque YaI Yaih main_marks caught_decode_price Yl7m mapped_host_price.
Theorem initial_main {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->YbZ root start(Yh guestFn_htr_new_payload_request)hash ->YbZ root start(Yh guestFn_verify_stateless_new_payload)verify ->YbZ root start(Yh guestFn_main) (Yl7m+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Yl7k _ _ _ _ checked_initial).
apply(Y2d main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Ydr;exact(Yaii _ _ _ _ _ D Q).
- apply YS4;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Ydr;intros s r t k M;exact(YaX8 s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yajf _ _ _ _ Reach)Shared)r t k).
+apply Ydr,Yaif.
- apply YajN.
- exact(main_tail_affine hash verify).
Qed.
Import QaFA Qty Qog QG Qj3 Qah QfC Qa38 QaF7 QaF9 QaF8 Qva Qg2.
Import ffi.
Import HostMemory.
Lemma Yl7n input fuel p tail a b:prefix_host_check fuel p=true ->fine_prefix fuel(YaI Yl7j)p=(Some a,tail) ->Ybs0 input tail b ->Ybs0 input p(a+b).
Proof.
revert p tail a b;induction fuel as[|n IH];intros p tail a b Safe Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[prefix_host_check]in Safe;apply Bool.andb_true_iff in Safe as[Left Rest].
cbn[fine_prefix]in Q;destruct(fine_prefix n(YaI Yl7j)p2)as[[v|]q]eqn:T;destruct(Yda(YaI Yl7j)p1)as[w|]eqn:V;try discriminate Q;injection Q as<- <-.
change(Ybs0 input(Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b)with(1+(w+(v+b)))by lia.
intros s M Big;apply Yr1.
+intros r t k;exact(YdY _ Yl7k _ _ V s r t k M).
+intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(IH _ _ _ _ Rest T Right u(YI _ _ _ _ E M)).
apply(Ybrz _ s u Big);[exact(Ybru _ _(Ybry(panSem.ffi s))p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma Yl7o input:Ybs0 input(Yh guestFn_main) (Yl7m+1845).
Proof.
apply(Yl7n input 14 _ _ _ _ startup_host_checked checked_initial).
change(Ybs0 input Ya1o(2+(84+(2+(84+(1+(299+(2+(2+Ybrn))))))))).
unfold Ya1o;apply Ybs2,Ybs2.
intros s M Big;apply(Yr1 _ _ _ 299(2+(2+Ybrn))).
- exact(YaX8 s(local_arg "z32") (panLang.Const(words.n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
pose proof(Ybrz input s u Big(Ybru _ _(Ybry(panSem.ffi s))_ clear_host_checked s u None M eq_refl E I)Sh)as Hu.
exact(Ybs3 input _ _ _(Ybs3 input _ _ _(fun st Map B=>Ybro input st Ynw Map B))u(YI _ _ _ _ E M)Hu).
Qed.
Definition Yl7p:=1+(Yl7m+1845).
Import list.
Local Opaque YpZ guestAst Yl7m.
Lemma Yl7q input(s:state 64 HostMemory):mapped s ->Y5Z input s ->QbT.Ybq s QG.entry_call Yl7p.
Proof.
intros M Big r t k E Good W;unfold QG.entry_call in E,W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),entry_declaration in E,W.
cbn[LENGTH MAP ZIP List.map]in E,W.
lazymatch type of W with context[if ?test then Some(YpZ,_)else None]=>destruct test eqn:Valid end;[|injection W as<-;change(1<=1+(Yl7m+1845));lia].
destruct(clock s=?0);[injection W as<-;change(1<=1+(Yl7m+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(YpZ,?st)]=>set(callee:=st)in*end.
destruct(evaluate(YpZ,callee))as[res u]eqn:Run.
destruct(Yaz YA YpZ callee)as[j J];rewrite J in W.
assert(NT:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Yl7o input callee M Big res u j Run NT J)as B.
destruct res as[exit|];[destruct exit|];injection W as<-;change(1+(j+0)<=1+(Yl7m+1845));lia.
Qed.
Theorem Yl7r input out:1073741808<Yy6 input ->Yajn input out Yl7p.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Ybs6 _ _ _ D)as Ffi.
assert(H:Y5Z input(set_clock k s0)).
{ unfold Y5Z;change(panSem.ffi(set_clock k s0))with(panSem.ffi s0);rewrite Ffi;repeat split;[exact(YamC _ _ _ D)|exact Big]. }
exact(Yl7q input _ M H res t j E ltac:(intros ->;exact O)W).
Qed.
Theorem startup_phases:phase_ok Oversized Yl7p/\phase_ok Main(Yl7m+main_tail_fixed).
Proof.
split;[exact Yl7r|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(initial_main QG.entry_call(set_clock k s0)hash verify(YamC guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
End QdW0.
Module QdW1.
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
Import QoN Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QoN QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QG QN QQ QaM QqO QcJ QJ Qab QoN QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QaT Qat Qas Qab ProtectedGlobal QT Qaj Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Q8p Qb3J Q6A SiteTracker QbX Qb34 QXX Q9O Qr5 QcFS QvP Qyp Qmv Qb3E QoN QbY QcGk QcGm QcGl QRa QAi QS7 QcI2 QJc QuY QkY QTV Qb3r QcGn Q4J QcGy QcGR Qavb Qavn Qa9 QhA Qdc QhI QfS QbXw QcGi QcIA QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp QaN QdOt QdOu QU QJ Qao Qay Qcz Qcg Qvu QAf QdOv QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition plain_end(r:option(panSem.result 64)):Prop:=match r with None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True|_=>False end.
Section Inversions.
Context {F:Type}.
Implicit Types s t u y z:state 64 F.
Lemma bind_inv key sh f args q s r t:evaluate(DecCall key sh f args q,s)=(r,t) ->plain_end r ->exists body ls rt v z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(q,set_var key v(set_locals(locals s)z))=(r,y) /\Yx t=Yx y/\ child_run(DecCall key sh f args q)s q(set_var key v(set_locals(locals s)z)) /\ forall k,source_work YA(DecCall key sh f args q)s=Some k ->exists j h,source_work YA body(set_locals ls(dec_clock s))=Some j/\source_work YA q(set_var key v(set_locals(locals s)z))=Some h/\k=YA(DecCall key sh f args q)+(j+h).
Proof.
intros E Good;pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;destruct Good].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;destruct Good].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;destruct Good|]. rewrite ?fix_clock_evaluate in E.
pose proof Z as Z';apply N.eqb_neq in Z'.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];try solve[injection E as<- <-;destruct Good].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;destruct Good].
pose proof Sh as Sh0;apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of E with context[evaluate(q,?entry)] =>destruct(evaluate(q,entry))as[o2 y]eqn:Qe;assert(Step:child_run(DecCall key sh f args q)s q entry)by(eapply continuation_run;eassumption)end.
injection E as<- <-;exists body,ls,rt,v,z,y.
split;[exact En|split;[exact B|split;[exact Qe|split;[reflexivity|split;[exact Step|]]]]].
intros k W;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,L,Z,B in W.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W;cbn beta iota in W.
rewrite Sh0 in W.
lazymatch type of Qe with evaluate(_,?entry)=_=>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W end.
injection W as<-;exists j,h;split;[exact J|split;[exact Hw|reflexivity]].
Qed.
Lemma Yl7s f args s r t:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->plain_end r ->r=None/\exists body ls rt v z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yx t=Yx z.
Proof.
intros E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;destruct Good].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;destruct Good].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;destruct Good|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in E;try solve[injection E as<- <-;destruct Good].
destruct(negb _)in E;injection E as<- <-;[destruct Good|].
split;[reflexivity|exists body,ls,rt,v,z;split;[exact En|split;[exact B|reflexivity]]].
Qed.
Lemma Yl7t key f args s t:evaluate(panLang.Call(Some(Some(Local,key),None))f args,s)=(None,t) ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yx t=Yx z.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in E;try discriminate E.
repeat match type of E with(if ?b then _ else _)=_=>destruct b;try discriminate E end;injection E as<-.
exists body,ls,rt,v,z;split;[exact En|split;[exact B|reflexivity]].
Qed.
Lemma Yl7u p q s r t:evaluate(Seq p q,s)=(r,t) ->(exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t)) \/(evaluate(p,s)=(r,t) /\r<>None).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;[right;injection E as<- <-;split;[reflexivity|discriminate]|left;exists u;split;[reflexivity|exact E]].
Qed.
Lemma YWm(s t:state 64 F):Yx t=Yx s ->room t=room s.
Proof. intro E;apply(f_equal snd)in E;change(globals t=globals s)in E;unfold room;now rewrite E. Qed.
Lemma Yl7v(s t:state 64 F):Yx t=Yx s ->has_heap s ->has_heap t.
Proof. intros E(low&H);apply(f_equal snd)in E;change(globals t=globals s)in E;exists low;now rewrite E. Qed.
Lemma body_is(s:state 64 F)f args body ls rt p:mapped s ->QJ.entry_call s f args body ls rt ->option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->body=p.
Proof.
intros M(vs&_&L&_)D;unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];cbn in D;injection D as ->;reflexivity.
Qed.
Lemma alloc_arg(s:state 64 F)body ls rt:mapped s ->QJ.entry_call s(strlit "alloc") [panLang.Const(n2w 56)]body ls rt ->body=Yh guestFn_alloc/\Ya(set_locals ls(dec_clock s)) (strlit "n") (n2w 56).
Proof.
intros M(vs&A&L&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals];vm_compute;reflexivity].
Qed.
Definition YRE:prog 64:=Yh guestFn_get_account.
Definition Yl7w:prog 64:=Yh guestFn_clear_account_preserving_balance.
Definition Yl7x:prog 64:=Yh guestFn_acct_copy.
Lemma Yl7y(s z:state 64 F)v:mapped s ->has_heap s ->evaluate(Yl7x,s)=(Some(panSem.Return v),z) ->room z+56<=room s.
Proof.
intros M H E.
assert(Shape:exists q,Yl7x=DecCall(strlit "b")One(strlit "alloc") [panLang.Const(n2w 56)]q/\floor_ok q=true)by(eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(q&Shape&Fl);rewrite Shape in E.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&_).
destruct(alloc_arg s body ls rt M En)as(-> &Arg).
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(alloc_room _ _ _ Me H Arg B)as(Up&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in Up.
pose proof(YI _ _ _ _ B Me)as Mx.
pose proof(proj1(YdS q(set_var(strlit "b")w(set_locals(locals s)x))y _ Fl Mx Hx Q eq_refl))as Down.
change(room(set_var(strlit "b")w(set_locals(locals s)x)))with(room x)in Down;rewrite(YWm y z T);lia.
Qed.
Theorem Yl7z(s z:state 64 F)v:mapped s ->has_heap s ->evaluate(Yl7w,s)=(Some(panSem.Return v),z) ->room z+56<=room s.
Proof.
intros M H E.
assert(Shape:exists a1 a2 a3 q,Yl7w=Seq(panLang.Call(Some(None,None)) (strlit "destroy_storage")a1) (DecCall(strlit "a")One(strlit "get_account")a2(Seq(panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")a3)q)) /\floor_ok(panLang.Call(Some(None,None)) (strlit "destroy_storage")a1)=true/\floor_ok q=true)by(eexists _,_,_,_;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]).
destruct Shape as(a1&a2&a3&q&Shape&F1&F2);rewrite Shape in E.
destruct(Yl7u _ _ _ _ _ E)as[(u&E1&E2)|(E1&_)].
2:{ destruct(Yl7s _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
destruct(YdS _ s u _ F1 M H E1 eq_refl)as(R1&Hu);pose proof(YI _ _ _ _ E1 M)as Mu.
destruct(bind_inv _ _ _ _ _ _ _ _ E2 Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&_).
pose proof(body_is u _ _ body ls rt YRE Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
destruct(YdS YRE _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2.
destruct(Yl7u _ _ _ _ _ Q)as[(c&C1&C2)|(C1&_)].
2:{ exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with context[match ?b with _=>_ end]=>destruct b end;discriminate C1. }
destruct(Yl7t _ _ _ _ _ C1)as(cb&cl&cr&cv&cz&Cn&Cb&Ct).
pose proof(body_is en _ _ cb cl cr Yl7x Mx Cn ltac:(vm_compute;reflexivity))as ->.
pose proof(Yl7y(set_locals cl(dec_clock en))cz cv Mx Hx Cb)as Take;change(room(set_locals cl(dec_clock en)))with(room en)in Take.
pose proof(YI _ _ _ _ C1 Mx)as Mc.
pose proof(YdS Yl7x _ cz _ ltac:(vm_compute;reflexivity) (Mx:mapped(set_locals cl(dec_clock en)))Hx Cb eq_refl)as(_&Hz).
pose proof(Yl7v cz c Ct Hz)as Hc.
destruct(YdS q c y _ F2 Mc Hc C2 eq_refl)as(R3&_).
rewrite(YWm cz c Ct)in R3;rewrite(YWm y z T);lia.
Qed.
End Inversions.
  Theorem paid_rounds {F} C g body(inv:state 64 F ->N ->Prop)price dear(step:forall s n v r u,inv s n ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut -> (forall j,source_work YA body(dec_clock s)=Some j ->j<=dear) /\(resumes r=true ->room u<=room s/\has_heap u) /\r<>Some panSem.Continue/\ (r=None ->(forall j,source_work YA body(dec_clock s)=Some j ->j+C*room u<=price+C*room s) /\exists m,m<n/\inv u m)):forall n s,inv s n ->has_heap s ->YdR C s(While g body) (YA(While g body)+(YA(While g body)+price)*n+dear).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I H G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)K B nt)as(Top&Fl&NoC&Next).
destruct(Yaz YA body(dec_clock s))as[j J];pose proof(Top j J)as Hj.
rewrite<-YaO,J in W.
destruct res as[res|].
- destruct res;cbn[Ykh]in W;try solve[contradiction NoC;reflexivity];injection W as<-;injection E as<- <-; (split;[cbn[owed resumes];try(destruct(Fl eq_refl)as(U&_));nia|first[discriminate|intros _;exact(proj2(Fl eq_refl))]]).
- cbn[Ykh]in W;destruct(Next eq_refl)as(Low&m&Lt&Im);pose proof(Low j J)as Lj;destruct(Fl eq_refl)as(U&Hu).
destruct(Yaz YA(While g body)u)as[h Hw];rewrite Hw in W.
destruct(IH m Lt u Im Hu _ _ _ E good Hw)as(X&Y);injection W as<-;split;[|exact Y].
assert(M1:(YA(While g body)+price)*(m+1)<=(YA(While g body)+price)*n)by(apply N.mul_le_mono_l;lia).
nia.
Qed.
End QdW1.
Module QdW2.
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
Import QN QT QQ QJ Qao Qay QdW1 QdOv QdOu QaN Qcz QbM Qhf Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition Yl80:prog 64:=Eval vm_compute in deletion_row.
Definition row_guard:exp 64:=Eval cbv beta iota delta[Yl80]in match Yl80 with DecCall _ _ _ _(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Definition row_args:list(exp 64):=Eval cbv beta iota delta[Yl80]in match Yl80 with DecCall _ _ _ xs _=>xs|_=>[]end.
Definition clear_args:list(exp 64):=Eval cbv beta iota delta[Yl80]in match Yl80 with DecCall _ _ _ _(Seq(If _(panLang.Call _ _ xs)_)_)=>xs|_=>[]end.
Definition Yl81:prog 64:=Eval cbv beta iota delta[Yl80]in match Yl80 with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition clear_call:prog 64:=panLang.Call(Some(None,None)) (strlit "clear_account_preserving_balance")clear_args.
Definition Y4i:prog 64:=If row_guard clear_call panLang.Skip.
Definition row_shape:shape:=Eval cbv beta iota delta[Yl80]in match Yl80 with DecCall _ sh _ _ _=>sh|_=>One end.
Lemma row_is:deletion_row=DecCall(strlit "s")row_shape(strlit "htab_item")row_args(Seq Y4i Yl81).
Proof. vm_compute;reflexivity. Qed.
Lemma row_floor:floor_ok deletion_row=true/\floor_ok clear_call=true/\floor_ok Yl81=true/\floor_ok Y4i=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yl82:exists e,Yl81=panLang.Assign Local(strlit "i")e.
Proof. eexists;vm_compute;reflexivity. Qed.
Definition Y1t item:N:=YA deletion_row+(item+(1+(YA Y4i+1+YA Yl81))).
Definition Yl83:prog 64:=Yh guestFn_htab_item.
Section Row.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F) (item dear:N).
Hypothesis Item:YbZ root start Yl83 item.
Hypothesis Dear:YbZ root start deletion_row dear.
Hypothesis Enough:dear<=56*C.
Implicit Types s u y:state 64 F.
Lemma Yl84 s r u:evaluate(Yl81,s)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
destruct Yl82 as(e& ->);intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?b with _=>_ end]=>destruct b end;injection E as<- _;auto.
Qed.
Lemma Yl85 s r u:evaluate(Y4i,s)=(r,u) ->plain_end r ->r=None/\((exists w,evaluate(clear_call,s)=(None,u) /\w<>n2w 0/\eval s row_guard=Some(ValWord w)) \/(u=s/\eval s row_guard=Some(ValWord(n2w 0)))).
Proof.
intros E P;unfold Y4i in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s row_guard)as[[[w]| |]|];try solve[injection E as<- _;destruct P].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[reflexivity|right;split;reflexivity].
- destruct(Yl7s _ _ _ _ _ E P)as(-> &_);split;[reflexivity|left;exists w;split;[exact E|split;[|reflexivity]]].
intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z.
Qed.
Lemma Yl86 s u:mapped s ->has_heap s ->evaluate(clear_call,s)=(None,u) ->room u+56<=room s.
Proof.
intros M H E;destruct(Yl7s _ _ _ _ _ E Logic.I)as(_&body&ls&rt&v&z&En&B&T).
pose proof(body_is s _ _ body ls rt Yl7w M En ltac:(vm_compute;reflexivity))as ->.
pose proof(Yl7z(set_locals ls(dec_clock s))z v M H B)as Take;change(room(set_locals ls(dec_clock s)))with(room s)in Take.
rewrite(YWm z u T);exact Take.
Qed.
Lemma row_end s r t:evaluate(deletion_row,s)=(r,t) ->plain_end r ->r=None.
Proof.
intros E P;rewrite row_is in E;destruct(bind_inv _ _ _ _ _ _ _ _ E P)as(body&ls&rt&v&z&y&_&_&Q&_).
destruct(Yl7u _ _ _ _ _ Q)as[(u&_&Q2)|(Q1&N)];[|exact(proj1(Yl85 _ _ _ Q1 P))].
destruct(Yl84 _ _ _ Q2)as[-> | ->];[reflexivity|destruct P].
Qed.
Lemma Yl87 s:eval s row_guard=Some(ValWord(n2w 0)) ->QbT.Ybq s Y4i(YA Y4i+1).
Proof.
intros G r t k E Nt W;unfold Y4i in W;rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;unfold ValWord in W;cbn beta iota in W.
rewrite(proj2(bool_decide_spec(n2w 0=(n2w 0:word 64)))eq_refl)in W;cbn[negb]in W.
apply(f_equal(fun o:option N=>match o with Some n=>n|None=>0 end))in W;change(YA Y4i+(1+0)=k)in W;rewrite<-W;apply N.le_refl.
Qed.
Lemma step_work s:QbT.Ybq s Yl81(YA Yl81).
Proof.
intros r t k E Nt W;destruct Yl82 as(e&Eq);rewrite Eq in*;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl.
Qed.
Theorem Yl88 s t k:reached root start deletion_row s ->mapped s ->has_heap s ->evaluate(deletion_row,s)=(None,t) ->source_work YA deletion_row s=Some k ->k+C*room t<=Y1t item+C*room s.
Proof.
intros R M H E W;pose proof(Dear s _ _ k R M E ltac:(discriminate)W)as Flat.
pose proof E as E0;pose proof W as W0;rewrite row_is in E,W.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&v&z&y&En&B&Q&T&Step&Work).
pose proof(body_is s _ _ body ls rt Yl83 M En ltac:(vm_compute;reflexivity))as ->.
destruct(Work k W)as(j&h&J&Hw&Sum).
assert(Rb:reached root start Yl83(set_locals ls(dec_clock s))).
{ rewrite row_is in R;eapply reached_child;[exact R|eapply bound_run;exact En]. }
pose proof(Item _ _ _ _ Rb M B ltac:(discriminate)J)as Hj.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YdS Yl83 _ z _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R1&Hz);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mz.
set(en:=set_var(strlit "s")v(set_locals(locals s)z))in*;change(mapped en)in Mz;change(has_heap en)in Hz;change(room z)with(room en)in R1.
destruct(Yl7u _ _ _ _ _ Q)as[(u&Q1&Q2)|(_&N)];[|contradiction N;reflexivity].
pose proof(YI _ _ _ _ Q1 Mz)as Mu.
destruct row_floor as(_&F1&F2&F3).
destruct(YdS Y4i en u _ F3 Mz Hz Q1 eq_refl)as(R2&Hu).
destruct(YdS Yl81 u y _ F2 Mu Hu Q2 eq_refl)as(R3&_).
rewrite(YWm y t T).
destruct(Yl85 _ _ _ Q1 Logic.I)as(_& [(w&Cl&_)|(Same&Zero)]).
- pose proof(Yl86 en u Mz Hz Cl)as Take;assert(X:room y+56<=room s)by lia;nia.
- assert(P:YdR C en(Seq Y4i Yl81) (1+(YA Y4i+1+YA Yl81))).
{ apply at_seq;[exact(Yyv C en _ _ F3 Mz Hz(Yl87 en Zero))|].
intros u' E' H';rewrite Q1 in E';injection E' as<-;exact(Yyv C u _ _ F2 Mu Hu(step_work u)). }
destruct(P _ _ _ Q ltac:(discriminate)Hw)as(X&_);cbn[owed resumes]in X.
assert(k<=YA deletion_row+(item+h))by(rewrite row_is;lia).
unfold Y1t;nia.
Qed.
End Row.
End QdW2.
Module QdW3.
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
Import QN QT QG QQ QJ Qao Qay Qaf QdW1 QdOv QdOr QdOu QbW Qgc Qbg QaW QU Qcz QbM Qhf Qcg Qlm Qj2 Qac.
Import QdW2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition paid_scan(g:exp 64) (b:prog 64)price dear L:N:=YA(While g b)+(YA(While g b)+price)*(L+1)+dear.
Lemma dec_child {F} key sh e b(s u:state 64 F):child_run(Dec key sh e b)s b u ->exists v,eval s e=Some v/\u=set_var key v s.
Proof. intro E;inversion E;subst;eexists;split;[eassumption|reflexivity]. Qed.
Lemma seq_child {F} p q c(s u:state 64 F):child_run(Seq p q)s c u ->(c=p/\u=s) \/(c=q/\evaluate(p,s)=(None,u)).
Proof. intro E;inversion E;subst;[left|right];split;try reflexivity;assumption. Qed.
Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem Yl89 C item dear cap:cap<2^63 ->dear<=56*C ->YkqE start cap ->YbZ QG.entry_call start Yl83 item ->YbZ QG.entry_call start deletion_row dear ->Ybt C QG.entry_call start YMZ(paid_scan(below(strlit "i")YQz)deletion_row(Y1t item)dear cap).
Proof.
intros Small Enough Count Item Dear.
destruct YkqC as(_&Stride&Fr).
set(I:=fun st:state 64 HostMemory.HostMemory=>exists j pos,Ya st(strlit "i") (n2w j) /\j<=w2n pos/\eval st YQz=Some(ValWord pos) /\w2n pos<=cap).
assert(Next:forall(s:state 64 HostMemory.HostMemory)j pos u r v,Ya s(strlit "i") (n2w j) ->j<=w2n pos ->eval s YQz=Some(ValWord pos) ->w2n pos<=cap ->eval s(below(strlit "i")YQz)=Some(ValWord v) ->v<>n2w 0 ->evaluate(deletion_row,dec_clock s)=(r,u) ->j<w2n pos/\((r=None \/r=Some Continue) ->Ya u(strlit "i") (n2w(j+1)) /\eval u YQz=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(YkLG s(strlit "i")YQz j pos v Hj Up ltac:(lia)ltac:(lia)G Nz)as Lt;split;[exact Lt|intro Way].
pose proof(YasS _ _ _ Stride(dec_clock s)(n2w j)Hj)as X;rewrite Run in X.
split;[|exact(Yceh(strlit "dcap")deletion_row s u r pos Fr Way Up Run)].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached QG.entry_call start YMZ s ->I s).
{ apply YkpE;[discriminate| |].
- intros q u s R E No;destruct YkqB as((D&Only) &Par&Hit).
pose proof(Ykpl Ykq6 u s q _ D(YN _ _(proj1 M)_ _ R)E Hit)as Mk.
pose proof(Yc7 _ _ _ _ _(proj1 M)R Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|exfalso;exact(No eq_refl)].
destruct(YkM _ _ _ _ _ Par(proj1 M)R Hit)as(x&Rx&Step).
rewrite deletion_shape in Step;destruct(dec_child _ _ _ _ _ _ Step)as(v&V& ->).
destruct(Count x Rx(path_mapped _ _ _ _ M Rx))as(tab&pos&Tab&Slot&Le).
pose proof(YLq _ _ _ _ _ Tab Slot V)as ->.
unfold Ykq8 in E;destruct(seq_child _ _ _ _ _ E)as[(Bad&_)|(_&Run)];[discriminate Bad|].
unfold set_i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists 0,pos.
split;[apply YaS|].
split;[apply N.le_0_l|].
split;[|exact Le].
unfold YQz;apply Ykq0;[discriminate|apply YaS].
- intros s v t r R(j&pos&Hj&Le&Up&Fit)G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run)as(Lt&Go);destruct(Go Way)as(Hj' &Up').
exists(j+1),pos;split;[exact Hj'|split;[clear -Lt;lia|split;[exact Up'|exact Fit]]]. }
intros s R Ms Hs;destruct(All s R)as(j0&pos0&Hj0&Le0&Up0&Fit0).
set(inv:=fun(st:state 64 HostMemory.HostMemory)n=>reached QG.entry_call start YMZ st/\mapped st/\ exists j pos,Ya st(strlit "i") (n2w j) /\j<=w2n pos/\eval st YQz=Some(ValWord pos) /\w2n pos<=cap/\n=w2n pos+1-j).
assert(P:YdR C s YMZ(YA YMZ+(YA YMZ+Y1t item)*(w2n pos0+1-j0)+dear)).
{ refine(QdW1.paid_rounds C _ deletion_row inv(Y1t item)dear _(w2n pos0+1-j0)s _ Hs).
2:{ split;[exact R|split;[exact Ms|exists j0,pos0;split;[exact Hj0|split;[exact Le0|split;[exact Up0|split;[exact Fit0|reflexivity]]]]]]. }
intros st n v r u(Rs&Mst&j&pos&Hj&Le&Up&Fit& ->)Hst G Nz Ck Run Nt.
assert(Rb:reached QG.entry_call start deletion_row(dec_clock st))by(eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz Ck)]).
destruct(Next st j pos u r v Hj Le Up Fit G Nz Run)as(Lt&Go).
split;[intros k W;exact(Dear _ _ _ k Rb Mst Run Nt W)|split;[|split]].
- intro Rr;exact(YdS deletion_row(dec_clock st)u r(proj1 row_floor)Mst Hst Run Rr).
- intros ->;pose proof(row_end _ _ _ Run Logic.I)as Bad;discriminate Bad.
- intros ->;split;[intros k W;exact(Yl88 C _ start item dear Item Dear Enough(dec_clock st)u k Rb Mst Hst Run W)|].
destruct(Go(or_introl eq_refl))as(Hj' &Up').
exists(w2n pos+1-(j+1));split;[clear -Lt;lia|split;[eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|exact Ck|exact Run|auto]]|split;[exact(YI _ _ _ _ Run Mst)|]]].
exists(j+1),pos;split;[exact Hj'|split;[clear -Lt;lia|split;[exact Up'|split;[exact Fit|reflexivity]]]]. }
intros r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[|exact Y].
assert(Mono:(YA YMZ+Y1t item)*(w2n pos0+1-j0)<=(YA YMZ+Y1t item)*(cap+1))by(apply N.mul_le_mono_l;clear -Fit0;lia).
unfold paid_scan;change(While(below(strlit "i")YQz)deletion_row)with YMZ;clear -X Mono;lia.
Qed.
End Loop.
End QdW3.
Module QdW4.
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
Import QN QT QG QJ Qay.
Import QdPX QdPa QdW1 QdOv QFv Qjq Qfl Qcl Qcn QcR Qej QdOu QdOx QdPO QbM Qhf Qcg Qj2.
Import QdW2 QdW3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition item_price:N:=Eval vm_compute in match Yjj Ysn(strlit "htab_item")with Some n=>n|None=>0 end.
Lemma Yl8A:Yjj Ysn(strlit "htab_item")=Some item_price.
Proof. vm_compute;reflexivity. Qed.
Definition Yl8B:N:=Eval vm_compute in match YJX[] (Yjj Ysn)deletion_row with Some n=>n|None=>0 end.
Lemma Yl8C:YJX[] (Yjj Ysn)deletion_row=Some Yl8B.
Proof. vm_compute;reflexivity. Qed.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YQz)deletion_row(Y1t item_price)Yl8B YksU.
Lemma item_decl:exists ps rt,FLOOKUP Yi(strlit "htab_item")=Some(ps,(Yl83,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Lemma del_paid_is:paid_scan(below(strlit "i")YQz)deletion_row(Y1t item_price)Yl8B YksU=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
  Theorem deletions_paid:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>Ybt heap_rate QG.entry_call(set_clock k s0)QdOv.YMZ del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YkqE(set_clock k s0)YksU))by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Ykry A B)Dels))).
intros input ctxt s0 k(Facts& (L&_) &Count);unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(YBK QG.entry_call(set_clock k s0)Ysn L)as E.
rewrite<-del_paid_is;refine(Yl89 _ M heap_rate item_price Yl8B YksU _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl83 rt item_price D Yl8A).
- exact(YUx QG.entry_call _[]_ E(List.Forall_nil _)_ _ Yl8C).
Qed.
End QdW4.
Module QdW5.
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
Import Qlf Qat Qa9 QaQ Qfk QaM QY QJ Qab QQ Qak QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QGg QFF QaW QfA Qyp QqO QPI QuY QSB QvG QY QkV.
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
Import QG QN QQ QaM QqO QcJ Qak QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG Qlf QqB QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QJ QY QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM Qak QFu Q9I Q9J QET Qh5 QqO Q2a Q8p Qb39 Qb3J Q6A SiteTracker QbX Qb3K Qb3L Qb3O QXX QcFO Q9O Qr5 QvP Qyp Qlf Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J QcGy QcGR QqB QcGO QcGQ Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QcFG QbXw QcGi QcIA QcFK QcFy QWx QiZ QcGX Qs9 Qay Qao QaP.
Import QaX QaW QWA QPM Qb1J Qhv Qcn QcR Qej QTO QdOp QdPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY QdOu QdOv QdOt QdOy QdPN Qcg Qff QdOx QdPO Qjq QjS Qfl QdLF QdPP QdPV Qak QbY QFv QdPb QIV QdSd QdW4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Deep.
  Variables(mark:prog 64->bool) (price:N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some price else if has_loop p then match p with|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b)) |If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YA p)) (deep_quote b) |DecCall key sh f args b=>plus(Some(YA p)) (plus(match YkUu prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b)) |_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Hypothesis Yl8D:forall p,mark p=true ->Ybt C root start p price.
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->Ybt C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price=n)as<-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as<-;reflexivity);exact(Yl8D p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply plus_some in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUt C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qvu.YkUx C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Deep.
Definition Yl8E(p:prog 64):option N:=deep_quote Ykq6 del_paid_price(YJX tx_loops(Yjj Yksz)) (Yjj Yksz) (Ybh Yl1c)400%nat p.
Definition Yl8F:N:=Eval vm_compute in match Yl8E Yae with Some n=>n|None=>0 end.
Definition Yl8G:list(mlstring*N):=[(strlit "process_transaction",Yl8F)].
Definition Yl8H:N:=Eval vm_compute in match row_price[] (Yjj Ysn)Yl8G YdC with Some n=>n|None=>0 end.
Definition Yl8I:N:=Eval vm_compute in YkVP heap_rate Yl8H.
Lemma Yl8J:YZ6(Yl8E Yae)Yl8F=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yl8K:YZ6(row_price[] (Yjj Ysn)Yl8G YdC)Yl8H=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yl8L:YkVP heap_rate Yl8H=Yl8I.
Proof. vm_compute;reflexivity. Qed.
Lemma Yl8M:Ye1 Ykq6 QG.entry_call=[YMZ].
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjj Ysn message_rows row_table row_price row_quote YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy del_paid_price deep_quote.
Theorem Yl8N:List.Forall(YaW QG.entry_call start)Ysn ->YcM heap_rate QG.entry_call start(Ybh message_rows) ->Ykre QG.entry_call start tx_loops ->YbZ QG.entry_call start(Yh guestFn_encode_receipt)receipt_price -> (forall sys s,reached QG.entry_call start Yae sys ->reached Yae sys merge_program s ->QbT.Ybq s merge_program Y5O) -> (forall sys,reached QG.entry_call start Yae sys ->Ybt heap_rate Yae sys YcTh Ykst) -> (forall sys,reached QG.entry_call start Yae sys ->Ybt heap_rate Yae sys(Yh guestFn_run_frames)Yl1W) ->Ybt heap_rate QG.entry_call start YMZ del_paid_price ->Ybt heap_rate QG.entry_call start Yae Yl8F.
Proof.
intros G Rows Loops Receipt Merge Builder Frames Sweep x Rx Mx Hx.
assert(Gl:List.Forall(YaW Yae x)Yksz).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt6(YktA _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykt7 _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yae x Yksz Gl)as E.
assert(Seed:YcM heap_rate Yae x(Ybh Yl1a))by exact(YktG _ _ _ _ _ _ _ Ykt8(Builder x Rx) (YktG _ _ _ _ _ _ _ Yl1e(Frames x Rx) (YktD _ _ _ _ Rx _ _ Rows))).
pose proof(Ykrg heap_rate Yae x[] (Yjj Yksz)_ E(List.Forall_nil _)Yl1a Yl1c Seed Yl1d)as Paid.
assert(Marked:forall p,Ykq6 p=true ->Ybt heap_rate Yae x p del_paid_price).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl8M in In;destruct In as[<-|[]];exact(Sweep s Rs). }
exact(deep_quote_ok Ykq6 del_paid_price _ _(Ybh Yl1c)400%nat heap_rate Yae x(YUx Yae x tx_loops(Yjj Yksz)E(YktE _ _ _ _ Rx _ Loops))E Paid Marked Yae Yl8F(some_value _ _ Yl8J)x(reached_root _ _)Mx Hx).
Qed.
Theorem Yl8O:List.Forall(YaW QG.entry_call start)Ysn ->Ybt heap_rate QG.entry_call start Yae Yl8F ->Ybt heap_rate QG.entry_call start YdC Yl8H.
Proof.
intros G P;refine(Ykrf heap_rate QG.entry_call start[] (Yjj Ysn)Yl8G YdC Yl8H(YBK _ _ _ G) (List.Forall_nil _)_(some_value _ _ Yl8K)).
exact(YktG _ _ _[]_ _ _ Ykt9 P(YktH _ _ _)).
Qed.
End Transaction.
Theorem Yl8P:YjL YFC YE1 ->YK2 ->builder_paid ->phase_ok Transactions Yl8I.
Proof.
intros G Bl B;assert(D:Yksu)by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
rewrite<-Yl8L;apply YkVR.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Ykry G Bl)(Yab _ _ covered_row_counts(Yab _ _ covered_receipt(Yab _ _(transaction_merge_work Ycn Yei)(Yab _ _ B(Yab _ _ D(Yab _ _(Yl1Z G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k(Facts& (L&Rows) &Counts&Receipt&Merge&Bld&Dels&Frames&Sweep).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
refine(Yl8O _ L(Yl8N _ M L Rows(tx_loops_ok _ M Counts Dels L)Receipt Merge Bld Frames Sweep)).
Qed.
End QdW5.
Module QdW6.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import Qsj QlT Qyj QFF QSB QvG.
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
Import QN QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J QdOu QdOv QdOt QdOy QFv Qcg QdPO Qjq Qfl QbY QdPb QdPc QdPd QdPo QdPq QdPr QdKM.
Import FrameIterationWork QrL QdQB.
Import QdQC QdSe QdKN QdW5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition Yl8Q(block:N):prices:=replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced Ykur PayloadTrie trie_price)Header payload_price)Block block)Attempt Ykvn)AccessList few_list_literal)Withdrawals Ykvo)AccessCheck few_check_price)StateRoot paid_root_price)SystemCall system_price)Requests requests_price)Transactions Yl8I.
Theorem Yl8R block:phase_ok Attempt Ykvn ->phase_ok Withdrawals Ykvo ->phase_ok Block block ->YmP YR YFC YE1 ->Ykrt ->YK2 ->YMp(Yl8Q block).
Proof.
intros At Wd Bk In Out Blob.
pose proof(Ykrv In Out)as D.
unfold Yl8Q.
refine(YEK _ _ _ _(Yl8P D Blob Ykvl)).
refine(YEK _ _ _ _(requests_phase D Blob Ykvm Ykvk)).
refine(YEK _ _ _ _(system_phase D Blob Ykvm Ykvk)).
refine(YEK _ _ _ _ paid_root_phase).
refine(YEK _ _ _ _ Ykax).
refine(YEK _ _ _ _ Wd).
refine(YEK _ _ _ _ access_list_few).
refine(YEK _ _ _ _ At).
refine(YEK _ _ _ _ Bk).
refine(YEK _ _ _ _ sharp_header_phase).
exact(YEK _ _ _ Ykus sharp_trie_phase).
Qed.
      End QdW6.
Module QdW7.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJY QJ Qcg QdJv.
  Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).
Local Opaque item_cost slices_cost.
  Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Theorem record_work F:@Yb1 F YA records_round record_step.
Proof.
refine(Ypa F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=record_step).
assert(Hx:forall k,k<=record_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=record_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=record_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,record_step,field_cost in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,record_step,hash_step in*;lia).
next_element In' j;unfold after,hash_step in*;lia.
Qed.
Theorem grant_work F:@Yb1 F YA grants_round grant_step.
Proof.
refine(Ypa F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grant_step).
assert(Hx:forall k,k<=grant_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grant_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=grant_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,grant_step,field_cost in*;lia).
Qed.
  Definition Yl8S:spec:=fun vs w kx kr=>(forall k,kx k) /\YkYu w/\forall v w' k,YkYu w' ->space w'<=space w -> (forall a n:word 64,v=panSem.RStruct[ValWord a;ValWord n] ->space w'+w2n(n*n2w 16)%w<=space w) ->kr v w' k.
Lemma Yl8T w a b:space(stored w a b)=space w.
Proof. reflexivity. Qed.
Ltac plain_heap:=repeat match goal with|- YkYu(stored ?x _ _) =>change(YkYu x)end.
Ltac hwalk:=repeat first[progress mwalk|progress visit|progress unfold YkYx,YkYz,Yl8S].
Definition Yl8U:specs:=[(strlit "rlp_list_count",YkYx);(strlit "alloc",YkYz);(strlit "rlp_item_total_unchecked",YkYx)].
Local Transparent Yi guestAst.
Ltac keeps:=eapply YkYy;[vm_compute;reflexivity|vm_compute;reflexivity].
Lemma Yl8V F:@specs_ok F Yl8U.
Proof. apply specs_cons;[keeps|apply specs_cons;[apply YkZ1|apply specs_cons;[keeps|apply specs_nil]]]. Qed.
Definition Yl8W(E:env)w0(n:word 64) (l:env) (w:world) (_:N):Prop:=exists i o,l=upd(strlit "off")o(upd(strlit "i")i E) /\YkYu w/\space w+w2n(n*n2w 16)%w<=w0.
Theorem Yl8X F:@spec_ok F(strlit "rlp_list_to_slices")Yl8S.
Proof.
apply(body_ok F Yl8U 60 _ _ _ _ _(Yl8V F)slices_decl eq_refl);intros vs w kx kr Sh(Hx&Hw&Hr).
destruct vs as[|p[|len[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_list_to_slices,Yl8U;cbn[Yh body].
hwalk.
all:try solve[apply Hx|assumption].
match goal with|- goes _ _(While _ _) ?E ?w1 _ _ _ _ _=>match E with context[(strlit "count",panSem.Val(Word ?n))]=>apply(Ye2(Yl8W E(space w)n));[eexists _,_;split;[reflexivity|split;[assumption|lia]]|]end end.
intros l u a(i&o& -> &Hu&Low);destruct i as[[i]|?|? ?];destruct o as[[o]|?|? ?].
all:apply kept_turn;[apply Hx|reduce;try split;try intro G].
all:hwalk;try solve[apply Hx|assumption].
all:first[apply Hr;[assumption|lia|intros a0 n0 Q;injection Q as<- <-;lia] |eexists _,_;split;[reflexivity|rewrite ?Yl8T;split;[plain_heap;assumption|lia]]].
Qed.
End QdW7.
Module QdW8.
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
Import QaP QeQ Qay QbM QT QN QQ Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJY QJ Qcz Qcg QdJv QdW7.
  Definition Yl8Y:specs:=[(strlit "rlp_item",YkYx);(strlit "rlp_list_to_slices",Yl8S);(strlit "alloc",YkYx);(strlit "memcpy",YkYx); (strlit "tx_fixed_bytes",YkYx);(strlit "tx_list_item",YkYx);(strlit "tx_scalar_word",YkYx);(strlit "tx_scalar_u256",YkYx)].
Local Transparent Yi guestAst.
Lemma alloc_keeps F:@spec_ok F(strlit "alloc")YkYx.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(Hx&Hw&Hr);rewrite YkZ0 in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?][|? ?]];try discriminate Sh.
refine(YkZ1 F _ _ _ YkZ0 s w _ kx kr M W L Sh _);split;[exact Hx|split;[exact Hw|]].
intros v w' k H Le;apply Hr;[exact H|lia].
Qed.
Lemma Yl8Z F:@specs_ok F Yl8Y.
Proof. repeat(apply specs_cons;[first[apply Yl8X|apply alloc_keeps|keeps]|]);apply specs_nil. Qed.
Local Opaque Yi guestAst.
Lemma quad_words(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->exists a b c d,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|c[|d[|? ?]]]]];try discriminate H;injection H as A B C D.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;destruct c as[[c]|?|? ?];try discriminate C;destruct d as[[d]|?|? ?];try discriminate D.
do 4 eexists;reflexivity.
Qed.
Ltac quads:=match goal with H:shape_of ?v=Comb[One;One;One;One] |- _=>let E:=fresh "E" in destruct(quad_words v H)as(? & ? & ? & ? &E);is_var v;subst v;clear H;cbv iota beta end.
Ltac counted:=match goal with H:forall a n,panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]=panSem.RStruct[ValWord a;ValWord n] ->_|- _=>specialize(H x y eq_refl)end.
Ltac ewalk:=repeat first[progress plain_heap|quads|pairs|counted|progress hwalk|parts|assumption|exact Logic.I|match goal with|- _/\ _=>split end].
Lemma Yl8a(a b:word 64):(if word_cmp NotEqual a b then n2w 1 else n2w 0:word 64)=n2w 0 ->a=b.
Proof. unfold word_cmp;destruct(bool_decide(a=b))eqn:E;[intros _;apply bool_decide_spec in E;exact E|intro H;vm_compute in H;discriminate H]. Qed.
Definition Yl8b x(E:env)w0(l:env) (w:world) (_:N):Prop:=exists j,l=upd x j E/\YkYu w/\space w<=w0.
Ltac grown:=repeat match goal with H:forall a n:word 64,_=_ ->_|- _=>specialize(H _ _ eq_refl)end;repeat match goal with H:(if word_cmp NotEqual _ _ then _ else _)=n2w 0|- _=>apply Yl8a in H;subst end.
Lemma Yl8c w m:space(YhsV w m)=space w.
Proof. reflexivity. Qed.
Lemma Yl8d:w2n((n2w 2*n2w 16)%w:word 64)=32.
Proof. vm_compute;reflexivity. Qed.
Lemma Yl8e:w2n((n2w 6*n2w 16)%w:word 64)=96.
Proof. vm_compute;reflexivity. Qed.
Theorem Yl8f F:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(records_round,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+32<=room s.
Proof.
refine(YkZ2 Yl8Y 60 _(List.map strlit["i";"recs";"lst"])32(Yl8Z F)_).
intros vs w L Hw;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,Yl8Y;cbn[Yh body].
ewalk.
match goal with|- goes _ _(While _ _) ?E ?w1 _ _ _ _ _=>apply(Ye2(Yl8b(strlit "j")E(space w1)));[eexists;split;[reflexivity|split;[assumption|apply N.le_refl]]|]end.
intros l1 u a(j& -> &Hu&Low);destruct j as[[j]|?|? ?].
all:apply kept_turn;[exact Logic.I|reduce;try split;try intro G].
all:ewalk;grown.
all:match goal with| |- Yl8b _ _ _ _ _ _=>eexists;split;[reflexivity|rewrite ?Yl8c,?Yl8T;split;[plain_heap;assumption|lia]] | |- _<=_=>rewrite ?Yl8c,?Yl8T in*;rewrite ?Yl8d in*;lia end.
Qed.
Theorem Yl8g F:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(grants_round,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+96<=room s.
Proof.
refine(YkZ2 Yl8Y 60 _(List.map strlit["i";"recs";"lst"])96(Yl8Z F)_).
intros vs w L Hw;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,Yl8Y;cbn[Yh body].
ewalk;grown.
all:rewrite ?Yl8c,?Yl8T in*;rewrite ?Yl8e in*;lia.
Qed.
End QdW8.
Module QdW9.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJY QdJq Qa4x.
  Definition both(P Q:list(panSem.v 64) ->panSem.v 64 ->Prop)vs v:=P vs v/\Q vs v.
Lemma both_ok F f n P Q:@spec_ok F f(priced n P) ->@spec_ok F f(returns Q) ->@spec_ok F f(priced n(both P Q)).
Proof.
intros A B ps body sh D s w vs kx kr M W L Sh(Hx&Hr)r t k E Nt K.
pose proof(A ps body sh D s w vs(fun k=>k<=n vs) (fun v _ k=>k<=n vs/\P vs v)M W L Sh(conj(fun _ H=>H) (fun _ _ _ H1 H2=>conj H1 H2))r t k E Nt K)as X.
pose proof(B ps body sh D s w vs(fun _=>True) (fun v _ _=>Q vs v)M W L Sh(conj(fun _=>Logic.I) (fun _ _ _ H=>H))r t k E Nt K)as Y.
destruct r as[[]|];try exact(Hx _ X).
destruct X as(w1&W1&Le&P1),Y as(w2&_&Q1);exists w1;split;[exact W1|exact(Hr _ _ _ Le(conj P1 Q1))].
Qed.
Definition in_domain(b:word 64):Prop:=YNL<=w2n b/\w2n b<Yct.
Definition Yl8h(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word b);panSem.Val(Word n)]=>n=n2w 32 ->in_domain b|_=>True end.
Lemma Yl8i b:YoB b ->in_domain b.
Proof. intro H;apply YhwF in H;unfold in_domain;word_facts;lia. Qed.
Lemma Yl8j b:ordinaryDomain b ->in_domain b.
Proof. intro H;apply YhwE in H;unfold in_domain;word_facts;lia. Qed.
Lemma Yl8k(b:word 64):(b+n2w 0)%w=b.
Proof. first[exact(proj1 WORD_ADD_0 b)|exact(proj2 WORD_ADD_0 b)]. Qed.
Ltac seen:=first[match goal with H:in_domain ?b|- in_domain ?b=>exact H end|match goal with H:YoB ?b|- in_domain ?b=>exact(Yl8i _ H)|H:ordinaryDomain ?b|- in_domain ?b=>exact(Yl8j _ H)|H:YoB(?b+n2w 0)%w|- in_domain ?b=>rewrite Yl8k in H;exact(Yl8i _ H)|H:ordinaryDomain(?b+n2w 0)%w|- in_domain ?b=>rewrite Yl8k in H;exact(Yl8j _ H)end].
  Definition Yl8l:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word a);panSem.Val(Word b);panSem.Val(Word n)]=>n=n2w 32/\(forall k,kx k) /\forall v w' k,in_domain b ->kr v w' k|_=>False end.
Definition Yl8m(E:env) (b:word 64) (l:env) (_:world) (_:N):Prop:=exists c,l=upd(strlit "i") (ValWord c)E/\(c=n2w 0 \/in_domain b).
Ltac closed_test:=match goal with|G:(if word_cmp _(n2w _) (n2w _)then _ else _)<>n2w 0|- _=>exfalso;apply G;vm_compute;reflexivity|G:(if word_cmp _(n2w _) (n2w _)then _ else _)=n2w 0|- _=>exfalso;vm_compute in G;discriminate G|G:(if word_cmp _(n2w _) (n2w _+n2w _)%w then _ else _)=n2w 0|- _=>exfalso;vm_compute in G;discriminate G end.
Ltac cwalk kx kr Hx Hr:=repeat first[closed_test|match goal with|- kx _=>apply Hx| |- kr _ _ _=>apply Hr;seen end|match goal with|- _/\ _=>split| |- forall _,_=>intro end|open_step].
Lemma Yl8n F:@spec_ok F(strlit "memeq")Yl8l.
Proof.
apply(body_ok F[]60 _ _ _ _ _ specs_nil YhwR eq_refl).
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];cbn[Yl8l]in H;try contradiction;clear Sh.
destruct H as(-> &Hx&Hr).
unfold guestFn_memeq;cbn[Yh body].
cwalk kx kr Hx Hr.
all:repeat(match goal with|- goes _ _(While _ _) ?E _ _ _ _ _ _=>apply(Ye2(Yl8m E b))end; [eexists;split;[reflexivity|first[left;reflexivity|right;seen|assumption]] |intros ? ? ? (? & -> & [->|?]);reduce;cwalk kx kr Hx Hr;try solve[eexists;split;[reflexivity|right;seen]]]).
Qed.
Theorem memeq_reads F:@spec_ok F(strlit "memeq") (returns Yl8h).
Proof.
intros ps body sh D s w vs kx kr M W L Sh(Hx&Hr)r t k E Nt K.
destruct(classic(exists a b,vs=[ValWord a;ValWord b;ValWord(n2w 32)]))as[(a&b& ->)|No].
- refine(Yl8n F ps body sh D s w _ kx kr M W L Sh(conj eq_refl(conj Hx _))r t k E Nt K);intros v w' j In;apply Hr;intros _;exact In.
- destruct r as[[]|];try apply Hx;eexists;split;[apply YB4|].
apply Hr;destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try exact Logic.I;intros ->;destruct No;do 2 eexists;reflexivity.
Qed.
  Fixpoint inner_loop(p:prog 64):prog 64:=match p with|While _ _=>p|Dec _ _ _ b|DecCall _ _ _ _ b=>inner_loop b|Seq a b|If _ a b=>match inner_loop a with panLang.Skip=>inner_loop b|q=>q end|_=>panLang.Skip end.
Definition Yl8o:=inner_loop(snd YamS).
Definition strided(p:word 64)j:=j=0 \/YNL<=w2n p/\w2n p+32*j<Yct+32.
Lemma Yl8p p j:strided p j ->in_domain(p+n2w(32*j))%w ->strided p(j+1).
Proof.
unfold strided,in_domain;intros[->|(Lo&Hi)] (A&B);right.
- change(32*0)with 0 in A,B;rewrite Yl8k in A,B;lia.
- assert(V:w2n(n2w(32*j):word 64)=32*j)by(rewrite small_word;word_facts;lia).
rewrite sum_value,V in B by(rewrite V;word_facts;lia);lia.
Qed.
Lemma Yl8q p j:strided p j ->j<=YgD/32+1.
Proof. unfold strided,YgD,YNL,Yct;intros[->|(A&B)];[lia|];lia. Qed.
Lemma Yl8r(v k:word 64)j:(v+(k+n2w j)*n2w 32=(v+k*n2w 32)+n2w(32*j))%w.
Proof. rewrite WORD_RIGHT_ADD_DISTRIB,word_mul_n2w,WORD_ADD_ASSOC,(N.mul_comm j);reflexivity. Qed.
Definition scan_price:N:=10000+2000*(YgD/32+3).
Definition Yl8s(E:env) (vh k:word 64) (l:env) (_:world) (a:N):Prop:=exists j v,strided(vh+k*n2w 32)%w j/\l=upd(strlit "j")v(upd(strlit "k") (ValWord(k+n2w j)%w)E) /\a<=2000*j.
Definition Yl8t(E:env) (l:env) (_:world) (a:N):Prop:=l=E/\a=0.
Definition Yl8u:specs:=[(strlit "memeq",priced YbKu(both(fun _ _=>True)Yl8h))].
Lemma Yl8v F:@specs_ok F Yl8u.
Proof. apply specs_cons;[apply both_ok;[apply YkYL|apply memeq_reads]|apply specs_nil]. Qed.
Theorem Yl8w F:@Yb1 F YA Yl8o scan_price.
Proof.
refine(Ypa F Yl8u 60 _(List.map strlit["j";"nb";"tx";"k";"nvh";"vh"])_(Yl8v F)_).
intros vs w L;destruct vs as[|j0[|nb[|tx[|k[|nvh[|vh[|? ?]]]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=scan_price).
assert(Hx:forall k,k<=scan_price ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=scan_price)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=scan_price)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold Yl8o,YamS,YAb,guestFn_is_valid_versioned_hashes,Yl8u;cbn[Yh body snd inner_loop].
destruct k as[[k]|?|? ?];[destruct vh as[[vh]|?|? ?]| |].
2-5:match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>apply(Ye2(Yl8t E));[split;reflexivity|]end;intros ? ? ? (-> & ->);reduce;mwalk;rewrite ?same_known in*;apply Hx;unfold after,scan_price in*;lia.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>apply(Ye2(Yl8s E vh k))end.
{ exists 0,j0;split;[left;reflexivity|split;[rewrite Yl8k;reflexivity|lia]]. }
intros l u b(j&v&St& -> &Pay);pose proof(Yl8q _ _ St)as Few.
assert(Room:b<=2000*(YgD/32+1))by lia.
apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,scan_price in*;lia|reduce].
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,scan_price in*;lia).
match goal with H:both _ _ _ _|- _=>destruct H as(_&Seen)end.
cbn[Yl8h]in Seen;specialize(Seen eq_refl);rewrite Yl8r in Seen.
eexists(j+1),_;split;[exact(Yl8p _ _ St Seen)|split;[|unfold after in*;lia]].
rewrite<-(plus_one j),WORD_ADD_ASSOC;reflexivity.
Qed.
End QdW9.
Module QdWA.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJY.
  Local Opaque item_cost.
Theorem wide_work F:@Yb1 F YA(Yh guestFn_tx_scalar_u256)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YST]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb1 F YA(Yh guestFn_tx_scalar_word)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb";"envcode"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|e0[|? ?]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?];destruct e0 as[[e]|?|? ?].
all:unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End QdWA.
Module QdWB.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qa8 Qbx QdJY QJ QkT Qe4 Quq Qpk Qcz Qcg Qvu QdJv QdW7 QdW8 Q7t QdJq Qa4x QdW9 QdWA QdQo QdQp Qff QdJu.
  Local Open Scope hol_string_scope.
Definition decode_rate:N:=Eval vm_compute in(YA(While records_test records_round)+record_step)/32+1.
Definition list_prices:=YaI(YkYI|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost)).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition records_flat:N:=Eval vm_compute in 2*YA(While records_test records_round)+record_step.
Definition grants_flat:N:=Eval vm_compute in 2*YA(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=Qvu.paid_quote C(Ym4 list_prices 0)list_prices(Ybh l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)).
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(Ym4 list_prices 0)list_prices(Ybh l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst YamS.
Definition versioned_round:=snd YamS.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YA(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YA(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YAb).
  Local Opaque list_prices.
Lemma list_prices_sound F:@Ydq F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices.
refine(YlX _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YlX _ _ _ _ _ _(YkYJ F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok Yl8o=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Y8I:YA(While records_test records_round)+record_step<=decode_rate*32/\YA(While grants_test grants_round)+grant_step<=decode_rate*96/\ YA(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)=Some records_paid/\ loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid/\ loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\ wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\ loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\ loop_quote hashes_rate[]rounds_flat YAb=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:Yhi root start list_prices.
Proof. intros f ps body sh n D Q;exact(Ydr _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:YcM C root start(Ybh l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->Ybt C root start q n ->loop_quote C l n p=Some k ->Ybt C root start p k.
Proof.
intros Rt Rg Q E;refine(Qvu.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:YcM C root start(Ybh l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Ybt C root start p k.
Proof.
intros Rt Rg E;refine(Qvu.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma records_loop_paid:Ybt decode_rate root start(While records_test records_round)records_flat.
Proof.
refine(YkYt 0 decode_rate 32 root start records_test records_round record_step(proj1 round_floors)ltac:(lia) (Yri 0 root start records_round record_step(proj1 round_floors) (Ydr _ _ _ _(record_work F))) (proj1 Y8I)_).
intros s v r u _ M H _ _ E R;exact(Yl8f F(dec_clock s)r u M H E R).
Qed.
Lemma grants_loop_paid:Ybt decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(YkYt 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia) (Yri 0 root start grants_round grant_step(proj1(proj2 round_floors)) (Ydr _ _ _ _(grant_work F))) (proj1(proj2 Y8I))_).
intros s v r u _ M H _ _ E R;exact(Yl8g F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:Ybt decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof. exact(loop_quote_ok decode_rate[]records_flat(Yh guestFn_decode_access_list)records_paid(While records_test records_round) (no_rate _ _ _) (or_introl eq_refl)records_loop_paid(proj1 quotes_checked)). Qed.
Lemma grants_ok:Ybt decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:Ybt decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:YcM decode_rate root start(Ybh rlp_rates))by exact(YkYr _ _ _ _ _ _ _ _ _ access_decl(YkYr _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:Yky(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Ybt decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkUv decode_rate _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env(YkYr _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Ybt decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid Yl8o(YkYr _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl) (Yri _ root start Yl8o scan_known(proj2(proj2(proj2 round_floors))) (Ydr _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(Yl8w F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YVw(globals u)+400<=YVw(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YVw;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(Ytr s h H U),(Ytr u g G V);lia.
Qed.
Lemma rounds_ok:Ybt hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(YkYt decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Y8I))_).
intros s v r u _ M H _ _ E R.
destruct(YdS versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(YkyL(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Ybt hashes_rate root start YAb hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YAb hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.
End QdWB.
Module QdWC.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab Qaw Qcy Qb6 Qai QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcn QcR Q7t.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcc Qar Qcg Qff QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB QdQn Qa4x.
  Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Theorem hashes_heap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YAb u ->has_heap u.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yld hashes_mark start u YAb 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*2952790018.
Theorem hashes_covered:YjL YAb hashes_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _(hashes_ok _ _)u r z j At Mu(hashes_heap _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate(room_cap u));unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
Definition Yl8x:N:=Eval vm_compute in 8514195507562038337002448+hashes_price.
  Theorem Yl8y:phase_ok Attempt Yl8x.
Proof. exact(YkyD hashes_price hashes_covered). Qed.
End QdWC.
Module QdWD.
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
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QkB QaR QN QG QkK QpF.
Import QkF Qat Qux Qko Qqi QdE QiM QtY QtI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfB d)h ->Yj h=Yj s ->cheap_destroys(YfB d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjZ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyC s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_destroys(item,(0,address))(YnF s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma creation_covered(d:bool)f k:bodyof f=YfB d ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(creation_round d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem create_covered:opcode_cheap(strlit "op_create")240.
Proof. apply(creation_covered false);vm_compute;reflexivity. Qed.
Theorem create2_covered:opcode_cheap(strlit "op_create2")245.
Proof. apply(creation_covered true);vm_compute;reflexivity. Qed.
End QdWD.
Module QdWE.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY QJ Qhj Qcn Qfl QhS Qwh Qzl QdPp QdKK QwD Qe4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition trie_price:N:=Eval vm_compute in YcAU set_price root_price.
Lemma trie_price_checked:YcAU set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;exact(YkKh _ _ sharp_set sharp_root). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=5000844651997473115768242.
Lemma payload_checked:Ym4(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ykai _ _ _ _ payload_checked).
refine(YL3 _ _ _ _ _ _ _ requests_known(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykaf _ _ _ _(Ykal _)requests_checked). }
refine(YL3 _ _ _ _ _ _ _ Ykuv(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykuu _). }
exact(YL3 _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End QdWE.
Module QdWF.
Import Q4x Qab.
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
Import Qas QT QQ Qaf QJ QG Q4l Q7m Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QaW.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ Qaf QJ QN QED Qat QiN Qas QG QY QaT Qav QDm Qtp Qbd QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QT Qav QKn QQ Qaf QJ Qab QY Qat QG Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qab QQ QG QN QT Qaf QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qe0 QJ SiteTracker QG QQ QN QT QY.
Import QbY Qdc QgI QaM Qab QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc Qbd.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QT QQ QbF Qaf QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qbd QaW QaM QcmW QcmU QaT Qas Qat Qhl QkM Qccb Qab Q1K Qav.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW QPJ QG2 QHj QaW Qav Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qaf QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qtp QlG Qqh QQ Qaf QJ QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QaQ QaM QY QJ Qab QQ QvP Qh5 QyK Qaf.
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
Import QaM QQ QbF QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QFF Qbd QaW Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QY QkV.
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
Import QG QN QQ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qab QQ QG QN QT Qaf QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qe0 QJ SiteTracker QG QQ QN QT QY.
Import QbY Qdc QgI QaM Qab QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc Qbd.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 QaW QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbd QG QQ QY QaW.
Import SourceSemantics.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ Qaf QJ QN QED Qat QiN Qas QG QY Qa9 QaT Qav Qr1 QDm Qqh Qtp Qbd.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QQ QY Qaf QdK QbY Qp1 QlG QtR QAV QeV Qav QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qab QQ QG QN QT Qaf QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qe0 QJ SiteTracker QG QQ QN QT QY.
Import QbY Qdc QgI QaM Qab QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc Qbd.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ Qaf QaM ProtectedGlobal Qav.
Import QQ QY QaT QG QaX QeV Qd5 Qe8 Qab QdK QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO Qbd QaW QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QbY Qp1.
Import Qbd QaW QsO.
Import QdSm QdSn QTR QPJ Qav Qdc.
Import QdSo QdJs Qp1.
Definition site_mark(p:prog 64):=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "process_general_purpose_requests")|_=>false end.
Definition scan_mark(p:prog 64):=match p with While _(Dec k _ _(Dec l _ _ _))=>bool_decide(k=strlit "logs")&&bool_decide(l=strlit "nl")|_=>false end.
Lemma Yl8z:Ye1 site_mark QG.entry_call=[Qp1.request_site].
Proof. vm_compute;reflexivity. Qed.
Definition Yl90 f:=negb(bool_decide(f=strlit "process_general_purpose_requests")).
Example first_tail:forallb(cut_entry tail_mark scan_mark Yl90)(functions guestAst)=true/\ YfA tail_mark scan_mark Yl90 QG.entry_call=true/\YfA tail_mark scan_mark Yl90 YUM=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example YeVA:forallb(cut_entry site_mark scan_mark Yl90)(functions guestAst)=true/\ YfA site_mark scan_mark Yl90 Yfs=true/\YfA site_mark scan_mark Yl90 YUM=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example excluded_site:forallb(YaD site_mark tail_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yl91(start s:S):mapped start ->reached QG.entry_call start YUM s ->exists b last e,reached QG.entry_call start YaM b/\reached YaM b Yfs last/\ lreach Yfs last Qp1.request_site e/\reached Qp1.request_site e YUM s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct first_tail as(T1&I1&O1).
destruct(Yfu _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc7 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfu _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc7 YK1 _ _ _ _ C R2 Mark2)as Z2;rewrite Yl2I in Z2;destruct Z2 as[<-|[]].
pose proof(YN _ _ C _ _ R1)as Cl.
destruct YeVA as(T3&I3&O3).
destruct(Yfu _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc7 site_mark _ _ _ _ C(reached_trans _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl8z in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&_).
exists b,last,e;split;[exact R2|split;[exact S2|split;[|exact S3]]].
exact(YMt site_mark tail_member _ _ _ _ excluded_site Closed Root Cl R3 Mark3).
Qed.
End QdWF.
Module QdWG.
Import Q4x Qab.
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
Import Qb5 Qas QT QQ QJ QG Q4l Q7m Qae Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP QZ Qaa Qau.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import Qc1.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qc0 Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU QlG QQ QJ QN QED Qat Qau QiN QZ Qaa Qas QG QY Qae Qai QaT Qd4 QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c Qcb.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QZ QT QU Qaa QKn QQ Qai QJ Qab QY Qau Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac Qb5.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qb5 Qqh QJ Qae Qaa Qai Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qau QZ Qcb Qh5 QxA Qa9 Qat QaT Qb5 Q3p QCB QIB Q38.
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
Import Qah Qc0 Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QZ Qaa QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qau Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QZ QT QU Qah QQ QbF Qac Qai QJ Qnu QY QN Qau QG Qae Qd4 Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT Qas Qat Qhl Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat Qb5 QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw Qcb Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qac QA2 QR3 Qaa QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ Qau.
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
Import Qb5 Qas QeN QT QU QH9 Qc1 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD Qd4 QVg QH1 Qsj Qhv QqH QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QU Qcb Qtp QlG Qqh QQ Qai QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 Qau QZ QaQ QaM QY QJ Qab QQ Qac QvP Qh5 QyK.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj Qb5 QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qah Qti QmH QEL QRP QFF Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp Qaa QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QY QkV.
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
Import QG QN Qai QQ QZ QaM Qb8 Qcb QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qb5 Qqh QJ Qae Qaa Qai Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qau QZ Qcb Qh5 QxA Qa9 Qat QaT Qb5 Q3p QCB QIB Q38.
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
Import Qah Qc0 Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QZ Qaa QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qau Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qcb Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qc0 Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ QJ QN QED Qat Qau QiN QZ Qaa Qas QG QY Qa9 Qae Qai QaT Qd4 Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QcqQ QG QJ QN QT QU QQ Qac QY Qah Qai Qc0 QdK QbY Qp1 QlG Qcb QtR QAV QZ Qae QeV QxA Qh5 QcqL QcqM.
Import QPz Qd4 Qcb QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qb5 Qqh QJ Qae Qaa Qai Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qau QZ Qcb Qh5 QxA Qa9 Qat QaT Qb5 Q3p QCB QIB Q38.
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
Import Qah Qc0 Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QZ Qaa QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qau Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qah QaT QG QU Qaa Qac QaX QeV Qd5 Qe8 Qab QdK Qai QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q QZ Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r Qcb Qd4 Qc1 QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QbY Qp1.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
  Lemma tail_shape:Yfs=Seq YDJ(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip(Seq Yuh YuT)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
  Import QhD.
Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->a<>Yuh ->lreach(Seq a b)s Qp1.request_site e ->exists w,evaluate(a,s)=(None,w) /\lreach b w Qp1.request_site e.
Proof.
intros Leaf Ne R;destruct(Qe0.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[unfold Qp1.request_site in E;injection E as Ea _;congruence| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yl1h start(high+1) ->Yl1g start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaM b ->reached YaM b Yfs last ->Ya last(strlit "pl")pl ->FLOOKUP(globals last)YaF=Some(ValWord nib) ->FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->Y7h start last bo arr pl rows n bs cell ->YwH start bo arr pl rows n bs cell raw stable rcs last ->Y2L last bo arr -> (exists num,Yl last stable 8=panSem.Word(n2w num) /\ num<=11439) ->lreach Yfs last Qp1.request_site e ->high+1<=clock e ->exists bo0 st count,FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo0) /\ Yl e bo0 72=panSem.Word st/\ Yl e st 8=panSem.Word(n2w count) /\ count<=11439.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart(num&LastNum&LimitNum)Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YDJ _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)W1)as(s2&E2&W2).
destruct(past_leaf Yh8 _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)ltac:(discriminate)W3)as(s4&E4&W4).
assert(Id:e=s4)by exact(Yfss Qp1.request_site s4 e ltac:(intros;discriminate)W4);subst e.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaM b(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip(Seq Yuh YuT))))s1)by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaM b(Seq Yh8(Seq panLang.Skip(Seq Yuh YuT)))s1)by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaM b(Seq panLang.Skip(Seq Yuh YuT))s3)by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaM b(Seq Yuh YuT)s3)by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(M1:mapped s1)by exact(YI _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YI _ _ _ _ E3 M1).
  pose proof(Yk5o start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(YDJ,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YDJ with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaF::strlit "heap_ptr"::strlit "ws"::Yag true::Yha) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaF::strlit "heap_ptr"::strlit "ws"::Yag true::Yha))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(YjyR _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YQg start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk5l start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl1r start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yn in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
  assert(At3:reached QG.entry_call start Yh8 s1)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj9s start s1 bo arr pl rows n bs cell ArrLo(YjyR _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjzf input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Y7h start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
destruct(proj1(proj1 Step3))as(rd&rn&rc&sd&sn&sc&_&_&_&hp&_&V&_).
destruct V as(_&Prior&_& (_&Slot) &_& ((_&Cnt&_) &_&Fits&_&Upper&Limit) &_&_& (Loc&_) &_).
destruct Prior as(_& (idx&h&key&log&bs1&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
exists bo,stable,num;split;[exact Bo|split;[exact Slot|split;[|exact LimitNum]]].
change(Yl s3 stable 8=panSem.Word(n2w num)).
pose proof(proj1(proj1 Step1))as(rd0&rn0&rc0&sd0&sn0&sc0&_&_&Ready0).
pose proof(Y17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready0)as Vec0.
assert(Own:Yqh s1 bo stable 24).
{ exists raw,rd0,rn0,rc0,stable,sd0,sn0,sc0;split;[exact Vec0|right;right;left;split;reflexivity]. }
unfold Yl;rewrite(proj2 Step3 stable 24 _ Own).
- rewrite G1;exact LastNum.
- destruct Vec0 as(h0&_&_&_&_& (_&_&_&Hd0&Up0&_)).
pose proof(w2n_lt h0);unfold YD;rewrite Yq by lia;lia.
Qed.
End QdWG.
Module QdWH.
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
Import Qe0 QJ SiteTracker QQ QN QT Qad Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaK QZ Qaa QaQ QbY Qdc QgI QaM Qab QY6 Qbg.
Import Qgw QvO.
Import QTw.
  Import Qd2q.
Definition Yl92 {F}(s t:state 64 F)l:=exists n,Yl s l 8=panSem.Word(n2w n) /\Yl t l 8=panSem.Word(n2w(n+1)) /\n+1<dimword 64.
Theorem Yl93 {F}(s z t:state 64 F)(floor l d0:word 64)c0 key e rv value:mapped s ->YML floor l d0 c0 s ->evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->Yl92 s t l.
Proof.
intros M(hp&data&n&cap&Heap& (FloorHp&Limit) &Words&Pos&Size&Cap0&Header&End&Place)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
destruct(Ye9I(YN1 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdUl s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
intros writer Val Write.
destruct(YbT writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
set(stop:=if n<?cap then hp else Yac hp(n2w(8*cap*2)))in*.
assert(Shape:0<capacity/\n+1<=capacity/\c0<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n stop/\ ((base=data/\capacity=cap) \/w2n floor<=w2n base)).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;try lia;solve[left;auto|right;lia]. }
destruct Shape as(Pos' &Size' &Cap' &Head' &End' &Place').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).
exists n;split;[exact Len|split;[|lia]].
destruct New as(_&N' &_);unfold Yl in*.
rewrite Keep;[exact N'|intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia].
Qed.
End QdWH.
Module QdWI.
Import Qat.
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
Import QZ QT QU Qan QQ QbF Qac Qaf QJ QY QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qkx QaM QcmW QcmU QaT QlS Qas Qat Qhl Qccb Qaj Qab Q1K Qaq Qwr QaQ Qbs QcO Quu QaL Qfd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA Qeq Qab QaO Qav Q0z QRB Q0N QYx Q0x Qe0 Qam QEY QaM QkC Q1R QNW QTU Qgw QaC QaZ Qcmh Qdc Q2s.
  Import QcrB QcrC QcrD.
Import QcrE Qd2q.
  Import QdWH.
Lemma push_step_moved(c x t:S)bo l P(floor d0:word 64)c0:mapped c ->reached Yb9 c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->Yan x bo 72 l ->YEh x l P ->YML floor l d0 c0 x ->evaluate(stable_push,x)=(None,t) ->exists w u,Yl92 x w l/\YML floor l d0 c0 w/\evaluate(YAl,w)=(None,u) /\(forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\ (forall a,P a ->memory w a=memory x a) /\mapped w/\memaddrs w=memaddrs x/\be w=be x/\ (forall lo,YkB(YQn lo)x ->YkB(YQn lo)w) /\ Yx t=Yx u/\memaddrs t=memaddrs u/\be t=be u/\ (FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,Yq3 a ->memory w a=memory x a) /\ reached stable_push x YAl w/\ forall q z,reached stable_push x q z ->YSs q=true ->reached YAl w q z.
Proof.
intros Mc From M Bo(Dom&Ptr)Live Moved Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold YhqQ in Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(YHU _ _ _ _ _ _ _ Run))):QJ.entry_call x(strlit "lst_push")(Y37 true)pc ls rt)as Enter.
assert(Types:shape_of rv=One/\shape_of rv=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock x=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
destruct(Ya5 _ _ _ _ Tail)as(w&Store&Rest).
destruct(YdUA true x pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YOd x _ _ _(YdQ x _ _ _ Bo)Dom Ptr)as Read.
change(eval x(Ybc(strlit "bo")(YUs true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(YKE true)rv(set_locals(locals x)z))(YdU1 true)=Some(ValWord v)).
{ destruct(Yvb _ _ _ _ Store)as(v&Ev).
refine((fun H=>_)(YdTx c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[YdTv List.In];auto)Ev)); [destruct H as(w0& ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(YdU2 true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold YhqQ.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v&Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(Yf8u x z w l P(YKE true)(YdU1 true)rv v M Live Call Val Store)as(_&Keep).
pose proof(Yjj5 x z w floor l d0 c0(YKE true)(YdU1 true)rv v M Moved Call Val Store)as MovedW.
destruct(Ybr _ _ _ _ Store)as(Loc&Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ Store)as(D2&_&B2&_).
exists w,u;split;[exact(Yl93 x z w floor l d0 c0(YKE true)(YdU1 true)rv v M Moved Call Val Store)|].
split;[exact MovedW|];split;[exact Rest|split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]]].
- intros k Ne;rewrite Loc;exact(Yat _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(YI _ _ _ _ Store(YI _ _ _ _ Call0 M)).
- intros lo Top;unfold YkB;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
exact(YjDF _(set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
{ split;[rewrite Glob;exact(YjEE x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(YjDj x z w l P(YKE true)(YdU1 true)rv v a M Live Call Val Store Hi). }
assert(Edge:reached stable_push x YAl w).
{ rewrite Shape;unfold YhqQ;eapply reached_child;[eapply reached_child;[apply reached_root|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call0 S1 S2)]|exact(seq_right_run _ _ _ _ Store)]. }
split;[exact Edge|intros q y At Mark].
pose proof(proj1 before_checks)as Closed;rewrite Shape in At;unfold YhqQ in At.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(p&v0&E1&N1)];[discriminate Mark|].
inversion E1;subst.
+match goal with E:QJ.entry_call x _ _ _ _ _,N:reached _ _ q y|- _=>pose proof(YeI YSs late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet;pose proof(YaR _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock x))=Yi)Quiet N);congruence end.
+match goal with E:QJ.entry_call x _ _ ?b0 _ _|- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ Enter E)as(? & ? & ?);subst end.
match goal with X:evaluate(?b0,?e0)=(Some(panSem.Return ?w0),?z0) |- _=>rewrite Call0 in X;injection X as<- <- end.
destruct(Ya3 _ _ _ _ N1)as[(<- &_)|(p1&v1&E2&N2)];[discriminate Mark|].
inversion E2;subst.
*destruct(Ya3 _ _ _ _ N2)as[(<- &_)|(p2&v2&E3&_)];[discriminate Mark|inversion E3].
*match goal with X:evaluate(_,_)=(None,?v),N:reached _ ?v q y|- _=>pose proof(eq_trans(eq_sym Store)X)as Z;injection Z as Z;rewrite Z;exact N end.
Qed.
Import Qbk Q2Y.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyY bo rcs j).
Local Abbreviation Inv0:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation YhV:=(QcrE.YhV bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log YhV).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first YhV caller).
Hypothesis Free:YKy O item bs arr tx msg YhV.
Hypothesis Facts:QcrE.YjEJ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YU raw 24 sd(8*sc).
  Definition vectors_after(z w:S):=exists hz,Yn z hz/\ (YML hz raw rd rc w/\YML hz stb sd sc w) /\YkB(YQn(w2n hz))w/\ (forall k,List.In k(strlit "bs"::strlit "ts"::YXq) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside YhV a ->memory w a=memory z a.
Theorem rows_exit_moved z t:Inv0 z ->reached Yb9 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->exists w u,Yl92 z w stb/\vectors_after z w/\reached Yb9 caller YAl w/\Carry w/\ FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(YAl,w)=(None,u) /\ Yx t=Yx u/\memaddrs t=memaddrs u/\be t=be u/\ (forall q y,reached receipt_rows z q y ->YSs q=true ->reached YAl w q y) /\ forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(YjDM O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb9 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjDU Yb9 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  destruct(YjDN[strlit "out"]store_leaf Yr2(fun f _=>YjED f)receipt_rows z(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybr _ _ _ _ Ev));exact E|rewrite(proj2(Ybr _ _ _ _ Ev));exact G])ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjEE u0 t0 f args b ls rt v(YN _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(Yuf,z)=(None,?m),B:caller_path _ _ _ YCv ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YI _ _ _ _ Loop Mz)as M1.
  set(P1:=fun a=>w2n a+8<=w2n hp/\(outside YhV a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\(outside YhV a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);cbn in Io;intuition lia. }
assert(Below:forall b len,YhV b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydo z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:YhV raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:YhV rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:YhV stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:YhV sd(8*sc))by(right;right;right;split;reflexivity).
destruct(QcrE.YY3 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDK O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QcrE.YQa O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YfDw z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,YeR z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->YhV d(8*cap) ->off=0 ->YML hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,YeR caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->YeR z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold YeR,Yl in*;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(Yjj7 z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(YjDG Yuf z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfEE u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(YhqX Yr2 stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YCv u1 p s ->YJ p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qaq.YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(YjDE YCv u1(w2n hp)(proj1 M1)NoInit Yr2 rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
  pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(QcrE.YY3 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YU in Hdr,Headers;cbn in Io;intuition lia. }
pose proof(Ydo z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yan x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yl in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDK O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QcrE.YQa O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
assert(Live2:YEh x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold YeR,Yl in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
assert(MovedStb:YML hp stb sd sc x).
{ refine(Yjj4 hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite<-(Ydo z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
destruct(push_step_moved caller x t1 bo stb P2 hp sd sc Mc Atx Mx Bx Slot72x Live2 MovedStb Push)as(w&u&Added&MovedW&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(reached_trans _ _ _ _ _ _ Atx Edge)as Atw.
assert(MovedRaw:YML hp raw rd rc w).
{ pose proof(YjDE YCv u1(w2n hp1)(proj1 M1)NoInit Yr2 rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &_).
refine(Yjj4 hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite<-(Ydo u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);cbn in Io;intuition lia).
rewrite Kw by(split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YXq) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside YhV a ->memory w a=memory z a).
{ split;[|split;[|split]].
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
exists w,u;split.
{ destruct Added as(n0&AddOld&AddNew&AddFit);exists n0;split;[|exact(conj AddNew AddFit)].
assert(Hkeep:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yl in AddOld|-*;rewrite<-Hkeep by(cbn;auto);exact AddOld. }
split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(QcrE.YQa O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early YhV Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y7v Yr2 YSs late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjEG _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-   intros c Nl Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(Qc0.YeO(strlit "nl")(Yuf,z)YjEF _ _ Loop(or_introl eq_refl));exact Nl).
rewrite(Sw a Hi).
rewrite(YjEC u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit(cut_path_reaches _ _ _ _ _(YhqX Yr2 stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(YjDl z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End QdWI.
Module QdWJ.
Import Qcrl Qat.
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
Import QZ QT Qan QQ QbF Qac Qai QJ QbR Qnu QaR QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qkx QaM QcmW QcmU QaT QlS Qas Qat Qhl Qnu QkM Qccb Qaj Qab Q1K.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 QaZ Qcmc QaM QkC.
Import Q82 Qcrn Qcro QbAw Qwr QaL QaR Qgw Qeq Qab Qd2q Qd2r Qd2s QdWH QdWI.
  Definition within(Y:word 64->N->Prop)(b:word 64)(len:N):=exists B L,Y B L/\w2n B<=w2n b/\w2n b+len<=w2n B+L.
Definition with_fresh(O:word 64->N->Prop)(lo stop:word 64):word 64->N->Prop:=fun b len=>O b len \/(w2n lo<=w2n b/\24<=len/\w2n b+len<=w2n stop).
Definition list_at_exit(Y:word 64->N->Prop)(floor l d0:word 64)(c0:N)(u:S):=exists d n c,YeR u l d n c/\0<c/\n<=c/\c0<=c/\w2n l+24<=w2n d/\((d=d0/\c=c0) \/w2n floor<=w2n d) /\within Y d(8*c).
Lemma runtime_within(s:S)bs tx msg fence first(Y V:word 64->N->Prop):Y7 s bs tx msg fence first Y -> (forall b len,V b len ->24<=len/\within Y b len) ->Y7 s bs tx msg fence first V.
Proof.
intros(hp&old&fresh&warm&H&A&Max&B1&T1&F1&M1&Fi&Bs&Ts&Bl&Tr&Wa& (Gr&Dis) &Un&Bounds)Sub.
exists hp,old,fresh,warm.
split;[exact H|split;[exact A|split;[exact Max|split;[exact B1|split;[exact T1|split;[exact F1|split;[exact M1|split;[exact Fi|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Bl|split;[exact Tr|split;[exact Wa|split;[|split;[exact Un|]]]]]]].
- split;[|exact Dis];intros r I;destruct(Gr r I)as(Ready&Away);split;[exact Ready|].
intros b len c k Vb Seg;destruct(Sub b len Vb)as(_&B&L&Yb&Lo&Hi).
pose proof(Away B L c k Yb Seg)as Gap;unfold YU in*;lia.
- intros b len Vb;destruct(Sub b len Vb)as(Wide&B&L&Yb&Lo&Hi);pose proof(Bounds B L Yb);lia.
Qed.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Lemma layout_more Y:(forall b len,O b len ->Y b len) ->Yqw Y ws item bs pl rows n bo arr tx log buf fence first.
Proof.
intro I;destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))).
Qed.
Section Fresh.
Variable W:word 64->N->Prop.
Hypothesis Free:YKy O item bs arr tx msg W.
Lemma fresh_packet(z w:S)hz:Pk z ->Yn z hz ->YkB(YQn(w2n hz))w -> (forall k,List.In k(strlit "bs"::strlit "ts"::YXq) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) ->memaddrs w=memaddrs z ->be w=be z -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside W a ->memory w a=memory z a) ->exists stop,Yn w stop/\w2n hz<=w2n stop/\Pk0(with_fresh O hz stop)w.
Proof.
intros P H(stop&Stop&Span&Al)Names Dom Byte Write.
exists stop;split;[exact Stop|split;[exact(proj1 Span)|]].
set(Y:=with_fresh O hz stop).
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(YjD5 O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free z w hz stop P H Stop Al Span Names Dom Byte Early Write)as Pw.
destruct(N.lt_ge_cases(w2n stop)(w2n hz+24))as[Small|Big].
{ split;[exact(proj1 Pw)|split;[|exact(proj2(proj2 Pw))]].
refine(Yen w bs tx msg fence first O Y _(proj1(proj2 Pw))).
intros b len[A|A];[exact A|lia]. }
clear Pw.
set(m:=set_memory(memory z)w).
assert(None0:YKy O item bs arr tx msg(fun _ _=>False))by(intros b len[]).
pose proof(YjD5 O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ None0 z m hz stop P H Stop Al Span Names Dom Byte Early(fun _ _ _ _=>eq_refl))as Pm.
assert(Own:Y7 m bs tx msg fence first Y).
{ refine(Y4d z m bs tx msg fence first hz stop O Y _(proj1(proj2 P))H Stop Al Span(Names _ ltac:(left;reflexivity))(Names _ ltac:(right;left;reflexivity))Dom Byte(fun _ _=>eq_refl)).
intros b len[A|(A&B&C)];[left;exact A|right].
destruct(proj1(proj2 P))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_).
pose proof(Ydo z hz h H Hh)as E;subst h;lia. }
pose proof(conj(proj1 Pm)(conj Own(proj2(proj2 Pm))):Pk0 Y m)as Py.
set(W1:=fun b len=>W b len \/(b=hz/\len=w2n stop-w2n hz)).
assert(Free1:YKy Y item bs arr tx msg W1).
{ intros b len[A|(-> & ->)].
- destruct(Free b len A)as((B&L&I&Fit) &Rest);split;[exists B,L;exact(conj(Inc _ _ I)Fit)|exact Rest].
- destruct(proj1(proj2 P))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Ydo z hz h H Hh)as E;subst h.
split;[exists hz,(w2n stop-w2n hz);split;[right;lia|lia]|split;[lia|split;[right;lia|]]].
intros c k Seg Hi;destruct Layout as(_&_&_&_&_&_&_&Sub).
pose proof(Bounds c k(Sub c k(or_intror(or_intror Seg))));unfold YU;lia. }
refine(YjD5 Y ws item bs pl rows n bo arr tx log buf msg fence first(layout_more Y Inc)W1 Free1 m w stop stop Py Stop Stop Al(conj(N.le_refl _)(proj2 Span))(fun _ _=>eq_refl)eq_refl eq_refl Early _).
intros a Lo Hi Out;change(memory w a=memory z a).
pose proof(Out hz(w2n stop-w2n hz)(or_intror(conj eq_refl eq_refl)))as Gap.
apply Write;[exact Lo|lia|intros b len A;exact(Out b len(or_introl A))].
Qed.
End Fresh.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YhV bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yee caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Ya1 start ws.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb9,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yj cut=Yj u.
Hypothesis Headers:YU raw 24 sd(8*sc).
Hypothesis Caps:3<=rc/\3<=sc.
Theorem prefix_vectors:Yl92 caller u stb/\exists Y lo, (forall b len,O b len ->Y b len/\w2n b+len<=w2n lo) /\(forall b len,Y b len ->O b len \/w2n lo<=w2n b) /\w2n first+88<=w2n lo/\ Pk0 Y u/\list_at_exit Y lo raw rd rc u/\list_at_exit Y lo stb sd sc u/\ Yan u bo 40 raw/\Yan u bo 72 stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YjGS O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YjGT O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(QdWI.rows_exit_moved O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers z t Inv At Tail)as(w&v&Added& (hz&H& (Mraw&Mstb) &Ptr&Nm&Dm&Bt&Wr) &Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YjEY O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(YjDr caller z w(Hz Nz)_)].
destruct(YjGP z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(fresh_packet W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=with_fresh O hz stop)in*.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(layout_more Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)by(intros s q A1 A2 A3 A4;exact(YjDI Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(Yjj8 O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(YjDH Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(YjCx Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(YjDJ Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(YjCX bs tx log msg fence first x y ls Kt)). }
assert(F1:Yx u=Yx cut)by exact(f_equal(@Yx HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
destruct(YjDI O ws item bs pl rows n bo arr tx log buf msg fence first W caller cut u F1 F2 F3 Whole)as(Pu&_&Su).
destruct Rows as(Raw&Stb&_).
assert(Slot:forall off l d count cap,YjEI O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->Yan u bo off l).
{ intros off l d count cap((Dom&Cell) &Sc&_).
split;[rewrite F2;rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|unfold Yl in*;rewrite(Su _ Sc);exact Cell]. }
assert(Hw:Yn w stop)by exact Stop.
assert(List0:forall off l d count cap,YjEI O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->3<=cap ->W d(8*cap) ->YML hz l d cap w ->list_at_exit Y hz l d cap u).
{ intros off l d count cap(_&_&_&_&_&_&Head)Three Reg(hp&d1&n1&c1&Hp&_& (V1&V2&V3) &Pos&Size&Cap&Hd&End&Place).
pose proof(Ydo w hp stop Hp Hw)as E.
assert(Same:forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
exists d1,n1,c1;split;[unfold YeR,Yl in*;rewrite !Same by(cbn;auto);auto|].
split;[exact Pos|split;[exact Size|split;[exact Cap|split;[exact Hd|split;[exact Place|]]]]].
destruct Place as[(-> & ->)|Far].
- destruct(Free _ _ Reg)as((B&L&I&Fit) &_);exists B,L;exact(conj(Inc _ _ I)Fit).
- exists d1,(8*c1);split;[right;subst;lia|lia]. }
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Ydo z hz h H Hh)as E;subst h.
split.
{ pose proof Stb as(_&_&_&_&_&_&ReceiptHead).
pose proof Inv as((_&_&ReceiptSz) &_).
destruct Added as(Receiptm&ReceiptA&ReceiptB0&ReceiptFit);exists Receiptm;split;[|split;[|exact ReceiptFit]].
- unfold Yl in ReceiptA|-*;rewrite ReceiptSz in ReceiptA by(apply ReceiptHead;cbn;auto);exact ReceiptA.
- assert(ReceiptEq:memory u(stb+n2w 8)%w=memory w(stb+n2w 8)%w).
{ apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(ReceiptHead 8 ltac:(cbn;auto)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
unfold Yl;rewrite ReceiptEq;exact ReceiptB0. }
exists Y,hz;split;[intros b len I;split;[exact(Inc _ _ I)|exact(proj2(proj2(Bounds b len I)))]|].
split;[intros b len[A1|A1];[now left|right;exact(proj1 A1)]|].
split;[exact Fh|split;[exact(proj1 Ju)|]].
split;[exact(List0 40 raw rd rn rc Raw(proj1 Caps)(or_intror(or_introl(or_intror(conj eq_refl eq_refl))))Mraw)|].
split;[exact(List0 72 stb sd sn sc Stb(proj2 Caps)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))Mstb)|].
split;[exact(Slot 40 _ _ _ _ Raw)|exact(Slot 72 _ _ _ _ Stb)].
Qed.
End Exit.
End QdWJ.
Module QdWK.
Import Qcrl QqA Qat.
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
Import QcD QZ QT Qah QQ QbF Qai QJ Qnu QaR QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qkx QaM QcmW QcmU Qe5 QaT Qas Qat Qhl Qnu QkM Qccb Qab Q1K.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr QaR Qab Qd2r Qd2s Qaw Qd2t QhN QeK QqA Qcsz Qe5 Qxs QBb QBc QvG QVz QJ3 QCD QcG QnJ Qbv QH0 QN Qae.
  Lemma runtime_low(s:S)bs tx msg fence first msg1 fence1 first1(O V:word 64->N->Prop):Y7 s bs tx msg fence first O ->YbF s msg ->Y7 s bs tx msg1 fence1 first1 V ->(forall b len,V b len ->w2n b+len<=w2n tx) ->Y7 s bs tx msg fence first(fun b len=>O b len \/V b len).
Proof.
intros(hq&old2&fresh2&warm2&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl2&Tr2&Wa2&G2&ND&Bounds) (Wo1&Wo2) (hp&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Fit)Low.
assert(Eo:old2=old).
{ apply(Yif s hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yif s hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
subst old2 fresh2.
exists hq,old,fresh,warm2;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R&Ap);split;[exact R|].
intros b len c k[J|J]Seg;[exact(Ap b len c k J Seg)|].
apply in_app_or in I as[I|I].
+exact(proj2(proj1 GT r(in_or_app _ _ _(or_introl I)))b len c k J Seg).
+left;pose proof(Yxf s msg warm2 Wa2 Wo1 Wo2 r I);pose proof(Ymk s hq r c k R Seg);pose proof(Low b len J);lia.
- intros b len[J|J];[exact(Bounds b len J)|].
unfold Yn in H,P;rewrite H in P;injection P as<-;exact(Fit b len J).
Qed.
Import QdWH QdWJ.
Theorem vectors_after_prefix input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet stop owns held(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yee caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb9,caller)=(None,cut) ->lower<=clock cut ->Yj cut=Yj u ->Y1b start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->YbF u msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet stop owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,Yii raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->Y7 caller bs tx msg fence first X ->Yl92 caller u stable/\exists(rdata1:word 64)(rn1 rcap1:N)(sdata1:word 64)(sn1 scap1:N)(lo:word 64),let V:=Yii raw rdata rcap stable sdata scap in let V1:=Yii raw rdata1 rcap1 stable sdata1 scap1 in rcap<=rcap1/\scap<=scap1/\Yl u bo 32=Yl caller bo 32/\ ((rdata1=rdata/\rcap1=rcap) \/w2n lo<=w2n rdata1) /\((sdata1=sdata/\scap1=scap) \/w2n lo<=w2n sdata1) /\ YSy u bo raw rdata1 rn1 rcap1 stable sdata1 sn1 scap1/\ (forall b len,X b len ->w2n b+len<=w2n lo) /\w2n first+88<=w2n lo/\(forall b len,V1 b len ->V b len \/w2n lo<=w2n b) /\ (forall w q,Yay u w q ->forall p k,YV q p k ->w2n p+k<=w2n lo) /\ Y7 u bs tx msg fence first(fun b len=>X b len \/V b len \/V1 b len \/(b=bo/\len=Yds bo arr)).
Proof.
intros D start Root U P Run Time Frame(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)Warm((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtX.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
set(V:=Yii raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Ydo caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,YhV bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World Lay Stor Pk Run Time u Frame O Own)as(_&Same).
pose proof Lay as((_&KeyEnd) &_&_&LogEnd&_&_&_&Sub).
assert(Fr:O fence(w2n first-w2n fence)).
{ apply Sub;left;right;split;reflexivity. }
assert(Field:forall o,o+8<=176 ->memory caller(msg+n2w o)%w=memory u(msg+n2w o)%w).
{ intros o Lt;symmetry;apply Same;assert(Eo:w2n(msg+n2w o)%w=w2n msg+o)by(apply Yq;pose proof(w2n_lt first);lia).
split;[exists fence,(w2n first-w2n fence);split;[exact Fr|split;[lia|split;[lia|unfold YD;lia]]]|].
intros b len I;right;pose proof(Older b len I);lia. }
assert(WarmC:YbF caller msg).
{ unfold YbF,load_table in*;rewrite !Field by lia;exact Warm. }
assert(Field32:Yl u bo 32=Yl caller bo 32).
{ pose proof Stor as(_&_& (_&_&_&_& (_& (In32&Out32)) &_) &_).
apply Same;split;[exact In32|].
assert(E32:w2n(bo+n2w 32)%w=w2n bo+32)by(apply Yq;pose proof(w2n_lt arr);lia).
intros b len[I|I];[exact(Out32 b len I)|].
assert(J:V b len)by(unfold V,Yii;tauto).
pose proof(Low88 b len J);rewrite E32;lia. }
set(VL:=fun b len=>V b len \/(b=bo/\len=Yds bo arr)).
assert(OwnV:Y7 caller bs tx msg1 fence1 first1 VL).
{ refine(Yen caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Yds;lia]. }
pose proof(YHp caller bs tx msg fence first O VL X(runtime_low caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjGe O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
destruct(QdWJ.prefix_vectors O1 ws item bs pl rows n bo arr tx log buf msg fence first(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)(proj1 World)be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World Stor1(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))))Run Time u Frame ltac:(left;lia)(conj RCap SCap))as(ReceiptAdded&Y&lo&Old&New&Lo&PkY& (d1&n1&c1&V1&P1&Z1&C1&H1&Pl1&W1) & (d2&n2&c2&V2&P2&Z2&C2&H3&Pl2&W2) &S1&S2).
pose proof(proj1(proj2 PkY))as OwnY.
pose proof OwnY as(top&_&_&_&Htop&_&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
assert(In0:forall b len,within Y b len ->w2n b+len<=w2n top)by(intros b len(B&L&I&Fit);pose proof(BoundY B L I);lia).
split;[exact ReceiptAdded|].
exists d1,n1,c1,d2,n2,c2,lo;cbn zeta.
split;[exact C1|split;[exact C2|split;[exact Field32|split;[exact Pl1|split;[exact Pl2|split;[|split;[|split;[exact Lo|split;[|split]]]]]]]]].
- exists top;split;[exact Htop|split;[exact S1|split;[exact S2|split]]].
+exact(conj V1(conj P1(conj Z1(conj H1(conj(In0 _ _ W1)Max))))).
+exact(conj V2(conj P2(conj Z2(conj H3(conj(In0 _ _ W2)Max))))).
- intros b len I;exact(proj2(Old b len(or_intror(or_intror I)))).
- intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+left;left;auto.
+destruct Pl1 as[(-> & ->)|F];[left;right;left;auto|right;exact F].
+left;right;right;left;auto.
+destruct Pl2 as[(-> & ->)|F];[left;right;right;right;auto|right;exact F].
- intros w q Live p y Seg;pose proof PkY as(_&_&_&Lv&_).
destruct(live_cache_unique u ws item w q Lv Live)as(_& ->).
exact(proj2(Old p y(or_introl(Sub p y(or_intror(or_intror Seg)))))).
- assert(Self:forall b len,O1 b len ->within Y b len)by(intros b len I;exists b,len;split;[exact(proj1(Old b len I))|lia]).
refine(runtime_within u bs tx msg fence first Y _ OwnY _).
assert(Wide:forall b len,V b len ->24<=len).
{ intros b len[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
intros b len[I|[I|[I|I]]].
+destruct RtX as(q1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundX).
split;[exact(proj1(proj2(BoundX b len I)))|exact(Self b len(or_intror(or_intror I)))].
+split;[exact(Wide b len I)|exact(Self b len(or_intror(or_introl(or_introl I))))].
+destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
*split;[lia|exact(Self raw 24(or_intror(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))].
*split;[lia|exact W1].
*split;[lia|exact(Self stable 24(or_intror(or_introl(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))))))].
*split;[lia|exact W2].
+split;[|exact(Self b len(or_intror(or_introl(or_intror I))))].
destruct I as(_& ->);unfold Yds;lia.
Qed.
End QdWK.
Module QdWL.
Import QJ9 QtP QZ Qaa Qau.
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
Import QUQ QWk.
Import QWc.
Import QVm QUK QV2 QJ9.
Import QWD Q7m.
Import QpH QqH QPv QBj QQj QBs QAW Q69 QTJ Q2B Q2O Qti Q0C QciA QtP QM1 Qcj6 Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 QVQ Q2N QKs Q4x.
Import QeN Qef QaM Qdc ProtectedGlobal QaX Qa5 QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qah Qaw.
Import QKL.
Import QXL Qev QX6.
Import QYm.
Import QYB QYO QT4 QtR Qp1 QbY Qak Qac QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QaQ QT Qag QlG QQ Qc4 QJ QN QED Qat Qau QiN QZ Qaa Qas QG QY Qae Qai QaT Qad Qtp Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qc3c Qcb QqB Qcns Q4l.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcps Q52 Qd2w QdBz QdC8 QdCC QdCD.
Import QJ9 QtP QZ Qaa Qau.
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
Import QUQ QWk.
Import QWc.
Import QVm QUK QV2 QJ9.
Import QWD Q7m.
Import QpH QqH QPv QBj QQj QBs QAW Q69 QTJ Q2B Q2O Q0C QciA QtP QM1 Qcj6 Qcng Qcnr Q3k Qcj9 QR3 QVQ Q2N Q4x.
Import QeN Qef QaM Qdc ProtectedGlobal QaX Qa5 QhI Qi7 QiW Qi5 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qah Qaw.
Import QKL.
Import QXL Qev QX6.
Import QYm.
Import QYB QYO QT4 QtR Qp1 QbY Qak Qac QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QaQ QT Qag QlG QQ Qc4 QJ QN QED Qat Qau QiN QZ Qaa Qas QG QY Qae Qai QaT Qad Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c Qcb QqB.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Qcpz Q4l QcjD Qcq5 Qcns QcjB Qti QKs Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qq5 QQb Qyj Qqh Qb8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qq2 QCD Q52 Qd2w Q9D QdBz QdC8 QdCC QdCD.
Import Qcrl Qat.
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
Import QZ QT Qag Qah QQ QbF Qac Qai QJ QY QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qad Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Qcmc QaM Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qaw Qd2t Qxs QBb QBc QvG QVz QcG QN Qev Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat Qb5 QQk Qcsz Q7S QcsI QaT QcsE QcsH Qa5 Qcb Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qak Qac QA2 QR3 Qaa Q7a QQ QGs Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ Qau.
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
Import Qb5 Qev Qas QeN QT Qai QJ Qab QpH QqH QPv QBj QQj QBs QN Qat QG Qaz QAW Qae QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO QEc QUQ QTs QWk QaT QWD QVg QH1 Qsj Qhv QqH QtW Qayp Qnx Qag QY QEL QTJ Q5S QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QZ QT Qag Qcb Qtp QlG Qqh QQ Qai Qc4 QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qlf Qat Qa9 Qau QZ QaQ Qfk QaM QY QJ Qab Qa5 QQ Qac Qak Qad QvP Qh5 QyK.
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
Import Parameters.
Import SourceSemantics.
Import QZ QaM QQ QbF Qac QJ Qa5 QN QG Qak QUY.
Open Scope N_scope.
Import Qhv Qsj Qb5 Qaz QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qev Qnx Qaw Qah Qti QmH QEL QRP QFF Qag Qb8 Qcrt QEQ QW3 Qcrr QDX Qaa QGs QQk Qcs4 QcsL Qcs3 QPI Qd5 QSB Qcsy Qcss QvG QHx QzJ QY QkV.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaM Qb8 Qcb QcJ Qak Qa5 QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Q52 Q9D Qd2m Qd3S Qd3U QJ3 QDo QvG Qxs QBb QBc Qc4 QCD Qlf QtW QHx QqB Qd3m QdBz QdC8 QdCC QdCD.
Import QdCE QdFh QdFp QdFk Qd2n Qd9Q Qd3T Qd2z Qd3p.
Local Opaque evaluate Yi guestAst.
  Local Example tail_keeps_ts:keeps_key(strlit "ts")Yipn Yee=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_keeps_buffer:keeps_key Ybm Yht Yae=true.
Proof. vm_compute;reflexivity. Qed.
Lemma head_contained(l d:word 64)o:w2n l+24<=w2n d ->o+8<=24 ->YD l 24(l+n2w o)%w.
Proof. intros A B;pose proof(w2n_lt d);unfold YD;rewrite Yq by lia;lia. Qed.
Lemma low_region_word(b0 a bo bs arr:word 64)len:w2n b0+len<=w2n arr+128 ->w2n bo+88<=w2n b0 ->w2n(YE bs)+64<=w2n bo ->w2n b0<=w2n a ->w2n a+8<=w2n b0+len ->YkAI bs arr a.
Proof. unfold YkAI;intros;split;lia. Qed.
Import QdTF QdWK QdWH.
Theorem transaction_lists input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yhq start lower ->Yfe start(lower+1) ->YkN start bo pl bs cell ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs cell ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->count_state start fin bo arr pl rows n bs cell ->YwH start bo arr pl rows n bs cell raw stable rcs en ->Yjit en fin rv lower site ls mid val caller z u mark ->reached QG.entry_call start YEk mark ->evaluate(YEk,mark)=(Some(panSem.Return rv),last) ->Yj fin=Yj last -> (YOj en bo bs arr ->YjLn start en caller u bs pl rows n bo arr) ->loop_writes start lower en caller bo arr pl rows n bs cell raw stable rcs ->Yl92 caller u stable/\Yl2r start lower en caller u fin bo arr pl rows n bs cell raw stable rcs.
Proof.
intros D start lower U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State StateF(Entry0&Clear0&buf&Kb&Sides)Path ToAfter After Same Scans Writes.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
assert(Fresh:reached QG.entry_call start fresh_tx_call en).
{ change Yae with(Seq fresh_tx_call(Ydv false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start en fresh_tx_call M Base eq_refl Fresh)as(tx&Pt&_&_&Al).
change(Yn en tx)in Pt.
assert(Sides0:YjjM(Yqh en bo)arr)by(intros c l J;exact(proj1(Sides c l J))).
pose proof(YjjO _ en bo bs arr(ex_intro _ tx(conj Pt Al))Sides0(fun c l J=>J) (YjzG _ _ _ _ Clear0))as Sel.
destruct(Yjj3 input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark D U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State Entry0 Sel Path(Scans Sel)Writes)as((PlSpot&KeyBo&Order) & (rdata&rn&rcap&sdata&sn&scap&tx1&log1&buf1&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&RCap&SCap&Ready&Ord&World) &CacheU&Watch).
destruct Path as(Trail&Seen&Enter&Body&Time&Name&Visit&End&Tz&Reach&Inc&Tmark&cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound0.
pose proof(Y17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as VecE.
set(V:=Yii raw rdata rcap stable sdata scap)in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
pose proof(path_mapped _ _ _ _ M Root)as Men.
  destruct(YL2 input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(_&Vectors&_).
assert(Heads:w2n bo+88<=w2n raw/\w2n raw+24+128<=w2n arr/\w2n arr+128<=w2n stable).
{ destruct Vectors as(r0&count&logs&ld&st&da& (_&_&_&Fields) &_&S1&S2&S3&S4&S5&_).
destruct(Fields 40 logs ltac:(cbn;tauto))as(_&_&F1);destruct(Fields 72 st ltac:(cbn;tauto))as(_&_&F2).
change(Yl first bo 40=Word logs)in F1;change(Yl first bo 72=Word st)in F2.
rewrite Raw in F1;injection F1 as<-;rewrite St in F2;injection F2 as<-;lia. }
destruct Heads as(HRaw&HArr&HStable).
pose proof VecE as(hE&PE&_&_& (_&_&_&HdR& (EdR&CapE)) & (_&_&_&HdS& (EdS&_))).
assert(hE=tx)by(unfold Yn in PE,Pt;rewrite PE in Pt;now injection Pt);subst hE.
assert(Vtx:forall b len,V b len ->w2n b+len<=w2n tx)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
pose proof World as(ReadyC& (RtC&_) &_&_&_&KbC&_).
pose proof RtC as(topC&_&_&_&_&_&_&_&_&_&_&_&_&TsC&_).
assert(tx1=tx).
{ assert(TsU:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx1)).
{ rewrite(proj2(Yaf _ _(proj1 edit_room_checks)_ _ _ _(proj1 Mc)tail_keeps_ts Reach));exact TsC. }
pose proof(Y9L start en u tx1 M Base Root Route TsU)as P1.
unfold Yn in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx1.
assert(buf1=buf).
{ pose proof(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _(proj1 Men)body_keeps_buffer Visit))as K1.
change Ybm with(strlit "bal_key_buf")in K1,Kb;rewrite KbC,Kb in K1;now injection K1. }
subst buf1.
pose proof Ord as(_&_&_&_&_&ArrBuf&_&BufTx&_).
assert(Heads0:w2n raw+24<=w2n stable)by lia.
assert(BoArr:w2n bo+88<=w2n arr)by lia.
assert(ArrTx:w2n arr+128<=w2n tx)by lia.
  destruct(Sel buf Kb)as(v&prev&Inner&hp0&registry&oldRegions&private&Arch).
destruct(Scans Sel buf v prev Inner hp0 registry oldRegions private Arch)as(tx2&log2&name2&dir2&floor2&packet2&stop2&msg2&fence2&first2&X2&_&Warm2&Data2&_&_&_&_&_&_&_&_&Input2&_&Rt2&_).
pose proof(proj1 Input2)as(top2&_&_&_&_&_&_&BsTx2&TxF2&FM2&MF2&_&_&Ts2&_).
assert(tx2=tx).
{ pose proof(Y9L start en u tx2 M Base Root Route Ts2)as P1.
unfold Yn in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx2.
destruct(QdWK.vectors_after_prefix input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log2 buf msg2 fence2 first2 private Inner cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ D Cont U P Run ltac:(lia)Frame Data2 Warm2 World RCap SCap Heads0 Vtx BoArr ArrTx Rt2)as(ReceiptAdded&rdata1&rn1&rcap1&sdata1&sn1&scap1&lo&RGrow&SGrow&Cell32&PlR&PlS&New&_&FLo&VLo&_&_).
fold V in VLo;set(V1:=Yii raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(TxLo:w2n tx<=w2n lo)by lia.
set(W:=fun b len=>(V b len \/V1 b len) /\w2n arr+128<=w2n b).
set(bx:=(n2w(w2n arr-88):word 64)).
assert(Bx:w2n bx=w2n arr-88)by(unfold bx;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt arr);lia).
assert(SidesV:YjkH V arr buf)by(intros b len J;exact(Sides b len(proj2(YpX _ _ _ _ _ _ _ _ _ _ b len VecE)J))).
assert(Watched:Yjiw(YjkI W bs pl rows n bo bx arr)en u u bs pl rows n bo bo arr).
{ apply Watch.
exact(YjkJ input ctxt s0 k lower en caller cut u bs pl rows n bo bx arr cell raw rdata rn rcap stable sdata sn scap rcs tx log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held rdata1 rn1 rcap1 sdata1 sn1 scap1 buf D Cont U P Run ltac:(lia)Frame Pt World RCap SCap Heads0 Vtx BoArr ArrTx BufTx Kb SidesV New ltac:(lia)ltac:(lia)). }
assert(ClearW:YQt W en bs arr).
{ refine(YjzH(Y2I(Yqh en bo)arr)W en bs arr tx Pt _ _(Clear0 tx Pt Al)).
- intros c l([J|J] &Hi).
+left;split;[exact(proj2(YpX _ _ _ _ _ _ _ _ _ _ c l VecE)J)|exact Hi].
+destruct(VLo c l J)as[J1|J1];[left;split;[exact(proj2(YpX _ _ _ _ _ _ _ _ _ _ c l VecE)J1)|exact Hi]|right;lia].
- pose proof State as(((_&_&_&Reads&_) &_) &_);eexists;exact Reads. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&KeyLo&_).
pose proof State as(((((_&_&PlBs&_) &_) &_) &_) &_).
destruct(YjkL start mark YEk M Base after_merge_marked ToAfter)as(top&Ptop&_&CapT&AlT).
change(Yn mark top)in Ptop.
assert(Lim:w2n top<=w2n Yy)by(change(w2n Yy)with scratchStart;exact CapT).
destruct(Yk02 W input ctxt s0 k en u mark bs pl rows n bo bx arr cell lower D M Base U P Root Route Inc Tmark(proj1(proj2 PlSpot))Sponge PlBs KeyLo KeyBo Order BoArr ltac:(lia)ltac:(lia)ltac:(lia)State Places(fun b final _ Fr _=>YjkV W en u b bs pl rows n bo bx arr ltac:(lia)ltac:(lia)Fr Watched)CacheU(ex_intro _ top(conj Ptop(conj AlT Lim)))ClearW Sides0(fun c l J=>conj(or_introl(proj1(YpX _ _ _ _ _ _ _ _ _ _ c l VecE)(proj1 J)))(proj2 J)))as(Low&RowsM&Later).
  pose proof(path_mapped _ _ _ _ M ToAfter)as Mm.
destruct(Yjiv mark last _ Mm After)as(Keys&Dom&Byte&Mem).
assert(KeysF:forall key,List.In key(strlit "heap_ptr"::strlit "ws"::Yag true::Yha) ->FLOOKUP(globals fin)key=FLOOKUP(globals mark)key).
{ intros key I;rewrite<-(Keys key I);exact(f_equal(fun s=>FLOOKUP(globals s)key)Same). }
assert(DomF:memaddrs fin=memaddrs mark)by exact(eq_trans(f_equal memaddrs Same)Dom).
assert(ByteF:be fin=be mark)by exact(eq_trans(f_equal be Same)Byte).
assert(MemF:forall a,memory fin a=memory mark a)by(intro a;exact(eq_trans(f_equal(fun s=>memory s a)Same)(Mem a))).
assert(PtF:Yn fin top)by(unfold Yn;rewrite(KeysF _(or_introl eq_refl));exact Ptop).
assert(SameTop:forall h,Yn mark h ->w2n h<=w2n top).
{ intros h H;unfold Yn in H,Ptop;rewrite H in Ptop;injection Ptop as ->;exact(N.le_refl _). }
destruct(Later fin(ex_intro _ top(conj PtF(conj AlT(conj SameTop Lim))))DomF ByteF(fun key I=>KeysF key ltac:(cbn in I|- *;unfold Ybm in I;intuition))MemF)as(ClearF&KeptF&RegionF&CacheF).
pose proof New as New0.
destruct New as(topU&PU& (_&Slot40) & (_&Slot72) & ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(YjkM u mark mark(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Route)))Inc eq_refl topU top PU RCapU Ptop)as Rise.
destruct(evaluate_invariants _ _ _ _ Inc)as(DomI&_).
pose proof(w2n_lt arr)as SmallA;pose proof(w2n_lt top)as SmallT.
assert(LowF:forall a:word 64,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bx ->memory fin a=memory u a)by(intros a A B;rewrite MemF;exact(Low a A B)).
assert(StF:forall o,o+8<=24 ->memory fin(stable+n2w o)%w=memory u(stable+n2w o)%w).
{ intros o Lo;refine(KeptF stable 24 _(conj(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))HStable)_).
exact(head_contained stable sdata o HdS Lo). }
pose proof Ord as(_&_& (_&LogBo&_) &KeyLog&_).
  assert(Plain:YjIe en u u bs pl rows n bo arr)by exact(Yjix _ en u u bs pl rows n bo arr Watched).
assert(LowGap:forall a:word 64,YkAI bs arr a ->memory fin a=memory u a).
{ intros a Ga;rewrite MemF.
refine(YkAL input ctxt s0 k lower en u mark bo arr pl rows n bs cell D U P(conj Places(ex_intro _ first(conj Rb Cat)))Root State(conj Sel _)Route Inc Tmark a Ga).
intros inc mark1 Inc1 _ _;pose proof(YkA1 en inc u(proj1 Men)Inc1 Route)as ->;exact Plain. }
assert(High88:forall b len,V1 b len ->w2n bo+88<=w2n b)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];clear - HRaw HdS RHd SHd Heads0;lia).
assert(DataF:forall b len a,V1 b len ->YD b len a ->memory fin a=memory u a).
{ intros b len a J(A1&A2).
assert(Sd:w2n b+len<=w2n arr+128 \/w2n arr+128<=w2n b).
{ destruct(VLo b len J)as[J1|J1];[exact(proj1(SidesV b len J1))|right;clear - J1 TxLo ArrTx;lia]. }
destruct Sd as[E|E].
- exact(LowGap a(low_region_word b a bo bs arr len E(High88 b len J)KeyLog A1 A2)).
- exact(KeptF b len a(conj(or_intror J)E)(conj A1 A2)). }
assert(ClkC:clock cut=clock u)by exact Clock.
split;[exact ReceiptAdded|].
exists tx,rdata,rn,rcap,sdata,sn,scap,log1,buf,dir1,floor1,msg1,fence1,first1,packet1,stop1,owns1,held,rdata1,rn1,rcap1,sdata1,sn1,scap1,cut,top.
split;[exact Pt|split;[exact(conj RCap SCap)|split;[exact VecE|split;[exact World|]]]].
split;[|split;[exact Vtx|split;[exact Run|split;[exact Frame|split;[clear - ClkC Tinc Tmark;lia|split;[exact New0|split;[exact PtF|split;[exact Lim|split;[|exact DataF]]]]]]]]].
- pose proof Places as(b9&_&_&_&_&F1&F2&_&_&F3).
unfold Yl2q;clear - LogBo Heads0 BoArr ArrTx KeyLog HRaw F1 F2 F3;repeat split;lia.
- intros h H;unfold Yn in H,PU;rewrite PU in H;injection H as<-;exact Rise.
Qed.
End QdWL.
Module QdWM.
Import QJ9 QtP QZ Qaa Qau.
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
Import QUQ QWk.
Import QWc.
Import QVm QUK QV2 QJ9.
Import QWD Q7m.
Import QpH QqH QPv QBj QQj QBs QAW Q69 QTJ Q2B Q2O Qti Q0C QciA QtP QM1 Qcj6 Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 QVQ Q2N QKs Q4x.
Import QeN Qef QaM Qdc QbB Qel ProtectedGlobal QaX Qa5 QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qgw QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import QKL QeA.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qp1 QbY Qak Qac QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QaQ QT Qag QU QlG QQ Qaf QJ QN QED Qat Qau Qbm QiN QZ Qaa Qas QG QY Qae Qai QaT Qa6 Qtp Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb Qc3c Qcb QqB Qcns Q4l.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcps Q52 Qd2w QdBz QdC8 QdCC QdCD.
Import QJ9 QtP QZ Qaa Qau.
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
Import QUQ QWk.
Import QWc.
Import QVm QUK QV2 QJ9.
Import QWD Q7m.
Import QpH QqH QPv QBj QQj QBs QAW Q69 QTJ Q2B Q2O Q0C QciA QtP QM1 Qcj6 Qcng Qcnr Q3k Qcj9 QR3 QVQ Q2N Q4x.
Import QeN Qef QaM Qdc QbB Qel ProtectedGlobal QaX Qa5 QhI Qi7 QiW Qi5 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qgw QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import QKL QeA.
Import QXL QX6.
Import QYm.
Import QYB QYO QT4 QtR Qp1 QbY Qak Qac QeV QeP QdO Qab QdK Qe8 Qd5 Qlf QaQ QT Qag QU QlG QQ Qaf QJ QN QED Qat Qau Qbm QiN QZ Qaa Qas QG QY Qae Qai QaT Qa6 Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c Qcb QqB.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Qcpz Q4l QcjD Qcq5 Qcns QcjB Qti QKs Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qq5 QQb Qyj Qqh Qb8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qq2 QCD Q52 Qd2w Q9D QdBz QdC8 QdCC QdCD.
Import Qcrl Qat.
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
Import QZ QT Qag QU Qah QQ QbF Qac Qai Qaf QJ QY QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qa6 QaM QcmW QcmU QaT Qas Qat Qhl Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Qcmc QaM Q82 Qcrn Qcro Qwr Qgw Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat QQk Qcsz Qcqj Q7S QcsI QaT QcsE QcsH Qa5 Qcb Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qak Qac QA2 QR3 Qaa Q7a QQ QGs Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ Qau.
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
Import Qas QeN QT QU Qai QJ Qab QpH QqH QPv QBj QQj QBs QN Qat QG QAW Qae QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO QEc QUQ QTs QWk Qbm QaT QWD QVg QH1 Qsj Qhv QqH Qag Qaf QY QEL QTJ Q5S QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz Qcqj QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QZ QT Qag QU Qcb Qtp QlG Qqh QQ Qai Qaf QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qlf Qat Qa9 Qau QZ QaQ QaM QY QJ Qab Qa5 QQ Qac Qak QvP Qh5 QyK Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QZ QaM QQ QbF QbB Qac QJ Qa5 QN QG Qak QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qah Qti QmH QEL QRP QFF Qa6 Qag Qb8 Qcrt QEQ QW3 Qcrr QDX QgG Qel Qaa QGs QQk Qcs4 QcsL Qcs3 Qd5 QSB Qcsy Qcss QvG QHx QzJ QY.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaM Qb8 Qcb QcJ Qak Qa5 QbB QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 Qah Qac QcvP QcvQ QAk QEQ QVg Qhv Qsj QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc QCD Qlf QHx QqB Qd3m QdBz QdC8 QdCC QdCD.
Import QdCE QdFh QdFp QdFk Qd2n Qd9Q Qd2z Qd3p.
Local Opaque evaluate Yi guestAst.
Import Qcqj QA2 Qd8A Qd9C QdT6 QdTG QdPK QdPE QdT9 QdTA QdTI QdTJ QdTE QdSm QdTF.
Local Opaque evaluate Yi guestAst.
Import QdTK QdWH.
Theorem rows_through_step input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkN start bo pl bs cell ->reached QG.entry_call start YaM first ->YbR first bo arr pl rows n bs cell ->Yl first bo 40=Word raw ->Yl first bo 72=Word stable ->Yl first bo 32=Word rcs ->reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->YwH start bo arr pl rows n bs cell raw stable rcs en ->Yjit en fin rv lower site ls mid val caller z u mark ->Yl92 caller u stable/\Yl2r start lower en caller u fin bo arr pl rows n bs cell raw stable rcs -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->Yl2w start low ->message_rows start low ->YkrU start low ->Yl2z start(low+13) -> (forall caller,reached QG.entry_call start Yee caller ->YkrM caller(fun _=>True)) ->block_rows raw stable en ->block_rows raw stable fin/\ Yl92 en fin stable.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path(ReceiptAdded&Lists)Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top&Pt& (RCap&SCap) &VecE&World& (LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front) &Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_& ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=Yii raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(HdRS:w2n raw+24<=w2n rdata/\w2n rdata+8*rcap<=w2n tx/\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? &_&_&_& (_&_&_& ? &_) &_);auto. }
destruct HdRS as(HdR&EdR&EdS).
  pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybk(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YzA _ _ _(YN _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State(Yk05 _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3) &_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_&_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yn in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_& (Jc&_) &_).
assert(log3=log1).
{ rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "journal")YdE Yae=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
  destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yn in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&FRn&_& (EdR1&_)) & (VWs&_&_&_& (EdS1&_))).
destruct(words_same en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yl in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")Yoq Yae=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yn in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:good_rows(row_below hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up tx hC w _ Bw);lia].
unfold Yl in*;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YD;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact Ix]. }
assert(NoT:Yl caller packet 24=Word(n2w 0) ->Yl caller packet 16=Word(n2w 0)).
{ unfold Yl;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yl caller packet 24<>Word(n2w 0) ->Yl2f caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:YjpD(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q& [] &_)]. }
assert(RowsU:rows_state(row_below hC)u raw stable).
{ refine(rows_after_message input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU) &ApartU).
assert(hU=topU)by(unfold Yn in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(words_same u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(YjAY caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YD;rewrite Yq by lia;lia. }
split;[|destruct ReceiptAdded as(num&Before&After&Bound);exists num;split;[|split;[|exact Bound]]].
2: { unfold Yl in Before|- *;rewrite MemC,(SameM stable 24(stable+n2w 8)%w)in Before.
- exact Before.
- right;right;left;split;reflexivity.
- apply head_contained with(d:=tx);[exact(Vtx stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|lia]. }
2: { unfold Yl;rewrite(KF stable 24 8)by(first[right;right;left;split;reflexivity|lia]);exact After. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[exact AlU|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold YeR,Yl in*.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up hC top w _ Bw);lia].
unfold Yl in*;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold YeR,Yl in*;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End QdWM.
Module QdWN.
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
Import Qdc QPM QaP QaX QWA QbY QET QOD QhA Qkb QzZ QaH Qap QfF Qqh Qlf Qa9 QvP Qh5 QyK QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z Qas5 QaQ QiF Qef Qnj Qha QgV Qaem Qow QhI Qdx QbBh QahY ProtectedGlobal Qcs7 QZ QT Qah QQ QbF Qac Qai QJ QN QG Qae QcmW QcmU QaT Qas Qat Qhl Qccb Qab Q1K Q92 Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE Q82 Qcmc QaM Qcrn QUM Qcro Q7S Qd0q.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkY QbL QT8 Qxs QDo QvG QFH QTC QX8 QJ3 Qct7 Qd99 Qd9C Qd9G Qd0r.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd9H.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qqh QQ Qai QJ QN Qat QG Qae.
Import HostMemory.
Import Qlf Qat Qa9 QZ QaQ QaM QJ Qab QQ Qac QvP Qh5 QyK.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qaw Qah Qti QmH QEL QRP QFF Qcrt QEQ QW3 Qcrr QDX Qaa QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QvG QHx QzJ QbL QkV.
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
Import QG QN Qai QQ QZ QaM QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 Qaw Qah Qac QcvP QcvQ QAk QEQ QVg Qhv Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD Qlf QHx QqB QkV QBO Qd3y Qd3x Qd6M Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QdDm Qd3p Qd3m Qd9H QdBn QeW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBZ QdBo QdT7 QdT6 Qd9H QdBp QdBN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qqh QQ Qai QJ QN Qat QG Qae.
Import HostMemory.
Import Qlf Qat Qa9 QZ QaQ QaM QJ Qab QQ Qac QvP Qh5 QyK.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qaw Qah Qti QmH QEL QRP QFF Qcrt QEQ QW3 Qcrr QDX Qaa QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QvG QHx QzJ QbL QkV.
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
Import QG QN Qai QQ QZ QaM QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 Qaw Qah Qac QcvP QcvQ QAk QEQ QVg Qhv Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD Qlf QHx QqB QkV QBO Qd3y Qd3x Qd6M Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QdDm Qd3p Qd3m Qd9H QdBn QeW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd9H.
Local Opaque evaluate Yi guestAst.
Import QdCE QdEh Qd3p Qd3m QdEr Qqh IRBackCapBuilderShift Qfl QdSm QdTE QdTF QdTK QdTI QdTJ QdTG QdPK QdPE QdPM QdP0 QdTM QdTN QdTP QdSf QdSn QdT5.
Local Opaque evaluate Yi guestAst.
  Import QdTQ QdWL QdWM QdWH QdJa QdJZ.
Definition receipt_rows(raw stable:word 64)(s:S):=block_rows raw stable s/\exists hp num,Yn s hp/\Yl s stable 8=panSem.Word(n2w num) /\ num<dimword 64/\ (num=0 \/2701131776+22000*num<=w2n hp).
Lemma Yl94 s t raw stable hp top:Yn s hp ->Yn t top ->2701131776<=w2n hp ->w2n hp+22000<=w2n top ->receipt_rows raw stable s ->block_rows raw stable t/\ Yl92 s t stable ->receipt_rows raw stable t.
Proof.
intros Hp Ht Lo Grow(_&h0&num&H0&Old&Small&Count) (Rows&j&A&Z&Bound).
assert(h0=hp)by(unfold Yn in H0,Hp;rewrite Hp in H0;now injection H0);subst h0.
rewrite Old in A;injection A as E.
rewrite !N.mod_small in E by lia;subst j.
split;[exact Rows|exists top,(num+1);split;[exact Ht|split;[exact Z|split;[exact Bound|right;lia]]]].
Qed.
Theorem rows_carried input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yhq start(high+1) ->Yfe start(high+1) ->Y43 start(high+1) ->Yjki start(high+1) ->rows_ready start high ->Yl1g start bo arr pl rows n bs c raw stable rcs ->Yl3B start(high+1)bo arr pl rows n bs c raw stable rcs(receipt_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YHx start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs(Rs&h0&num&H0&Sz&Bd&Cnt).
destruct(Yk6X start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_& ((rdata&rn&rcap&sdata&sn&scap&_&_& (_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_)) &_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
split.
2: { assert(h0=hp)by(unfold Yn in H0,H;rewrite H in H0;now injection H0);subst h0.
exists top,num;split;[exact T|split;[|split;[exact Bd|lia]]].
destruct Rs as(h1&d&m&cap&d2&m2&cap2&H1&_&_&_&_&_&_&_&_&_&Hd&Ed&_).
assert(h1=hp)by(unfold Yn in H1,H;rewrite H in H1;now injection H1);subst h1.
pose proof(w2n_lt hp);unfold Yl in*;rewrite Keep;[exact Sz| | | ];rewrite Yq by lia;lia. }
refine(block_rows_framed raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
pose proof(Yl3K input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)as Fresh.
split;[exact(fresh_rows bo arr raw stable t Fresh)|].
destruct Fresh as(rd&sd& (hp&H&_&_&_& ((_&W&_) &_)) &_).
exists hp,0;split;[exact H|split;[exact W|split;[vm_compute;reflexivity|left;reflexivity]]].
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(Yjiu start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YkV9 start u high M(Yaa _ _ _ D)U P ltac:(lia)Ru)as(hp&fp&sp&Ptr&Ord).
destruct(body_grows u v hp fp sp rv(path_mapped _ _ _ _ M Ru)Ptr Ord Run)as(top&Ht&Grow&_).
refine(Yl94 u v raw stable hp top(proj1 Ptr)Ht(proj1 Ord)Grow Ys _).
refine(QdWM.rows_through_step input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers(proj1 Ys)).
refine(QdWL.transaction_lists input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Yk05 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Yk05 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
End QdWN.
Module QdWO.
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
Import Qdc QPM QaP QaX QWA QbY QET QOD QhA Qkb QzZ QaH Qap QfF Qqh Qa9 QvP Qh5 QyK QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QFF Qb8 QqH QGs QH1 QEL QEQ Q7Z Qas5 QaQ QiF Qef Qnj Qha QgV Qcy Qaem Qow QhI Qdx QbBh QahY Qagw ProtectedGlobal Qcs7 QT QbF Qai QJ QN QG Qd4 Qc1 QcmW QcmU QaT Qas Qat Qhl Qccb Qab Q1K Q92 Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqp QU Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE Q82 Qcmc QaM Qcrn QUM Qcro Q7S Qd0q.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qpx QkY QbL QT8 Qxs QDo QvG QFH QTC QX8 QJ3 Qct7 Qd99 Qd9C Qd9G Qd0r.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd9H.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qqh Qai QJ QN Qat QG.
Import HostMemory.
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5 QyK.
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
Import QaM QbF QJ QN QG QUY Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qaw Qti QmH QEL QRP QFF Qb8 Qcrt QEQ QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QvG QHx QzJ QbL.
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
Import QG QN Qai QaM Qb8 QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 Qaw QcvP QcvQ QAk QEQ QVg Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QBO Qd3y Qd3x Qd6M Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd9V QdBp QdBq QdCD QdCO Q3Y Qpx QdDl QdDm Qd3p Qd3m Qd9H QdBn QsC QeW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBZ QdBo QdT7 QdT6 Qd9H QdBp QdBN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qqh Qai QJ QN Qat QG.
Import HostMemory.
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5 QyK.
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
Import QaM QbF QJ QN QG QUY Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qaw Qti QmH QEL QRP QFF Qb8 Qcrt QEQ QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QvG QHx QzJ QbL.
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
Import QG QN Qai QaM Qb8 QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 Qaw QcvP QcvQ QAk QEQ QVg Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QBO Qd3y Qd3x Qd6M Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd9V QdBp QdBq QdCD QdCO Q3Y Qpx QdDl QdDm Qd3p Qd3m Qd9H QdBn QsC QeW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd9H.
Local Opaque evaluate Yi guestAst.
Import QdCE QdEh Qd3p Qd3m QdEr Qqh Qcy Qb6 Qcl IRBackCapBuilderShift Qfl QdSm QdTE QdTF QdTK QdTI QdTJ QdTG QdPK QdPE QdPM QdP0 QdTM QdTN QdTP QdSf QdSn QdT5 Quc Qcn.
Local Opaque evaluate Yi guestAst.
  Import QdTQ QdWN QdEg QdSh QdSf.
Definition Yl95(start:S)(lower:N):=forall b last,reached QG.entry_call start YaM b ->reached YaM b Yfs last ->lower<=clock last ->exists bo arr pl rows n bs c raw stable rcs nib,Yl1g start bo arr pl rows n bs c raw stable rcs/\ Ya last(strlit "pl")pl/\ FLOOKUP(globals last)YaF=Some(ValWord nib) /\FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\ w2n nib+64<=w2n c/\w2n nib+64<=w2n pl/\ Y7h start last bo arr pl rows n bs c/\ YwH start bo arr pl rows n bs c raw stable rcs last/\ Y2L last bo arr/\receipt_rows raw stable last.
Theorem exit_facts_at input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YoL start ->YIO start ->low+17<=clock start ->YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->Yl95 start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts) &_);destruct(Facts ltac:(lia))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Yk3a input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(rows_ready_holds input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(Yl3Q input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>receipt_rows raw stable)D U P Seeds Rest Txs Scans Writes(fun bo arr pl rows n bs c raw stable rcs At=>QdWN.rows_carried input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)b last Rb Rl Tl)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Rows))))))))).
Qed.
  Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem covered_exit_facts_hold:covered_starts(fun _ _ s0 k=>Yfi 17 s0 k ->Yl95(set_clock k s0)(1+1)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)by(intros p s r t A Q;exact(Ykim 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(exit_facts_at input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End QdWO.
Module QdWP.
Import Q4x Qab.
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
Import Qas QT QQ QJ QG Q4l Q7m Qae Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP QZ.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ QJ QN QED Qat QiN QZ Qas QG Qae QaT QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QZ QT QKn QQ QJ Qab Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaw QaI Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qcy Qb6 Qae.
Import QZ QbY Qac Qdc QgI QaM Qab QY6 QaZ QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QZ QT Qah QQ QbF Qac QJ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT Qas Qat Qhl QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 QaZ Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qaw Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw QaI Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qac QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ.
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
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qtp QlG Qqh QQ QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QZ QaQ QaM QJ Qab QQ Qac QvP Qh5 QyK.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QEL QRP QFF Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QbL QaI QkV.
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
Import QG QN QQ QZ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaw QaI Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qcy Qb6 Qae.
Import QZ QbY Qac Qdc QgI QaM Qab QY6 QaZ QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QbL QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ QJ QN QED Qat QiN QZ Qas QG Qa9 Qae QaT Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QQ Qac Qaw Qah QaI QdK QbY Qp1 QlG QtR QAV QZ Qae QeV QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qae Qaw QaI Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qcy Qb6 Qae.
Import QZ QbY Qac Qdc QgI QaM Qab QY6 QaZ QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ Qah QaT QG Qaw Qac QaX QeV Qd5 Qe8 Qab QdK QaI QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q QZ Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QbY Qp1.
Import Qafk QsO Qb6.
Import QdSm QdSn Qdc.
Import QCY.
Import Qf9 QaP Qcs Qap Qbp QaX.
Import QpE Qab.
Import QaN5 Qaw Qcy Qa3.
Import Qfy QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr Qb6 QmN Qb8.
Import QDK QahP Qafk.
Import Qcl Qcn QxJ QcR Qej Qfl IRBackCapBuilderShift QaI SiteTracker Qahu QdSo QdT3.
Import QcrS QcrH QcrG QdP5 QdSp QdSw QdT1 QdT2 Qay.
Local Opaque evaluate Yi guestAst source_work.
  Import QdWG QdWO QdWN QdWF QdJs QdT5 QdTQ.
Definition Yl96(s:S) :=exists e bo st n,reached Qp1.request_site e YUM s/\ mapped e/\ FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ Yl e bo 72=panSem.Word st/\ Yl e st 8=panSem.Word(n2w n) /\ n<=11439.
Lemma Yl97:covered_starts(fun _ _ s0 k=>Yfi 17 s0 k ->forall s r t,reached QG.entry_call(set_clock k s0)YUM s ->evaluate(YUM,s)=(r,t) ->Yl96 s).
Proof.
pose proof(QdWO.covered_exit_facts_hold QcR.Ycn Qej.Yei)as Exits.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ YkLD(Yab _ _ Yei Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t As E.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdYQ input ctxt s0 k D Sites Entries)as Inputs.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl91 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ykim 17 s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yas _ _ _ _ Rest)as Z;lia. }
assert(Cl:1+1<=clock last)by(pose proof(Yas _ _ _ _(Y8 _ _ _ _ Way));lia).
destruct(Exit Late b last Rb Tail Cl)as(bo&arr&pl&rows&n&bs&cell&raw&stable&rcs&nib&V&Pl&Nib&N0&Nc&Np&C&L&A&Receipts).
assert(Cap:exists num,Yl last stable 8=panSem.Word(n2w num) /\num<=11439).
{ destruct Receipts as((hpEnd& ? & ? & ? & ? & ? & ? &HEnd&MaxEnd&_) &hp&num&Hp&W&_&Bound).
assert(hp=hpEnd)by(unfold Yn in HEnd,Hp;rewrite HEnd in Hp;now injection Hp);subst hp.
change(w2n hpEnd<=2952790016)in MaxEnd;exists num;split;[exact W|lia]. }
destruct(QdWG.loop_tail_to_requests input ctxt s0 k 1 b last e bo arr pl rows n bs cell raw stable rcs nib D U1 P1 Seeds(Yl2b input ctxt s0 k 1 D U1 P1)V Rb Tail Pl Nib N0 Nc Np C L A Cap Way Ce)as(bo0&st&cnt&Props).
exists e,bo0,st,cnt;split;[exact Rest|split;[|exact Props]].
exact(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Tail) (Y8 _ _ _ _ Way)).
Qed.
End QdWP.
Module QdWQ.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QgW QaX QG.
Import SourceSemantics.
Import Qac QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qac Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK.
Import QlG QaYv QbY QaX.
Import SiteTracker Qp1 QdWF QdJs QTR Qav.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QdSo.
Definition local_calls f:=tail_member f&&Yl90 f.
Lemma Yksd:forallb(YaD scan_mark local_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_scope:excludes_site(fun _=>false)local_calls Yg5=true/\ forallb(YaD(fun _=>false)local_calls)(functions guestAst)=true/\ excludes_site scan_mark local_calls YuT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yl98 {F}(s sys:state 64 F):mapped s ->reached request_site s YUM sys ->exists en,lreach Yg5 en YUM sys/\ globals en=globals s/\ memory en=memory s.
Proof.
intros M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq Yuh YuT)in E;inversion E;subst.
- destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold Yuh in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yg5,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split.
exact(YMt scan_mark local_calls Yg5(set_locals ls(dec_clock u))YUM sys Yksd(proj1(proj2 scan_scope)) (proj1 scan_scope) (proj1 M)Rest eq_refl).
split;reflexivity.
- pose proof(YaR _ _ Yksd YuT _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E))) (proj2(proj2 scan_scope))Next)as Bad;discriminate Bad.
Qed.
End QdWQ.
Module QdWR.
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
Import QN QT QU Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN.
Import QaIw QcQ.
Lemma Yl99 {F}(s:state 64 F)j n:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nr")(n2w n) ->eval s(Yc8f "nr")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc8f loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YeS in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.
Import QdJs Qdo.
Definition Yl9A {F} n(s:state 64 F)j:=j<=n/\ Ya s(strlit "i")(n2w j) /\ Ya s(strlit "nr")(n2w n).
Lemma Yl9B {F}(x y:state 64 F)n j w r:n<=31457280 ->Yl9A n x j ->eval x YkYa=Some(ValWord w) ->w<>n2w 0 ->evaluate(YZe,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Yl9A n y(j+1).
Proof.
intros Small(Le&I&Nn)G Nz Run Active.
change(eval x(Yc8f "nr")=Some(ValWord w))in G.
rewrite(Yl99 x j n Le ltac:(change(n<=4294967296);lia)I Nn)in G.
destruct(j<?n)eqn:C;[apply N.ltb_lt in C|injection G as<-;contradiction].
pose proof(YhI(strlit "i")YZe 1 eq_refl(dec_clock x)_ I)as Delta.
rewrite Run in Delta.
destruct Active as[->| ->];[|exact(False_ind _ Delta)].
split;[lia|split].
- rewrite word_add_n2w in Delta;exact Delta.
- unfold Ya;rewrite(Ybg(strlit "nr")YZe eq_refl _ _ _ Run Logic.I);exact Nn.
Qed.
End QdWR.
Module QdWS.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw.
Import QdWR QdJs SiteTracker QsI Qe0 QxC QZ Qdd QSA QUo.
Lemma Yl9C {F} n(s u:state 64 F):n<=31457280 ->Yl9A n s 0 ->lreach YUM s YUM u ->exists j,Yl9A n u j.
Proof.
intros Small Initial Path.
destruct(QxC.YdOA YkYa YZe s(fun st=>exists j,Yl9A n st j)YUM u(ex_intro _ 0 Initial)ltac:(intros x y r w(j&Cur)Guard Nz Cl Run Live;exists(j+1);exact(Yl9B x y n j w r Small Cur Guard Nz Run Live))Path)as[(_&H)|(x&w&_&_&_&Bad)].
- exact H.
- pose proof(Yfsg _ _(QSA.lreach_sub _ _ _ _ Bad))as Fail;exfalso;apply(N.lt_irrefl(psize YZe));eapply N.lt_le_trans;[|exact Fail];vm_compute;reflexivity.
Qed.
Lemma cursor_at {F} n(s u:state 64 F)bo st:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yl s bo 72=panSem.Word st ->Yl s st 8=panSem.Word(n2w n) ->n<=31457280 ->lreach YkYZ s YUM u ->exists j,Yl9A n u j.
Proof.
intros Bo Slot Count Small Path.
unfold YkYZ,Yh in Path;cbn[guestFn_process_general_purpose_requests body]in Path.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Path)as[(Bad&_)|(a&A&Pa)];[discriminate Bad|].
destruct(YgT _ _ _ A)as(va& ->).
lazymatch type of A with eval ?p(panLang.Load One ?e)=_=>pose proof(YlY p e(bo+n2w 72)%w _ ltac:(cbn[eval OPT_MMAP];rewrite Bo;reflexivity)A)as Eq end.
unfold Yl in Slot;rewrite Slot in Eq;injection Eq as<-.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Pa)as[(Bad&_)|(b&B&Pb)];[discriminate Bad|].
destruct(YgT _ _ _ B)as(vb& ->).
lazymatch type of B with eval ?p(panLang.Load One ?e)=_=>pose proof(YlY p e(st+n2w 8)%w _ ltac:(cbn[eval OPT_MMAP set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)B)as Eq2 end.
change(Yl s st 8=panSem.Word vb)in Eq2;rewrite Count in Eq2;injection Eq2 as<-.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Pb)as[(Bad&_)|(c&C&Pc)];[discriminate Bad|].
destruct(Qe0.YmD _ _ _ _ _ _ _ _ Pc)as[(Bad&_)|(p&ls&rt&val&z&_&_&_&Pd)];[discriminate Bad|].
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Pd)as[(Bad&_)|(d&D&Pe)];[discriminate Bad|].
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Pe)as[(Bad&_)|(e&E&Pf)];[discriminate Bad|].
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Pf)as[(Bad&_)|(f&H&Pg)];[discriminate Bad|].
injection H as<-.
destruct(Qe0.lreach_seq _ _ _ _ _ Pg)as[(Bad&_)|[Loop|(mid&_&L)]];[discriminate Bad| |].
- refine(Yl9C n _ u Small _ Loop);split;[lia|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity].
- pose proof(QSA.lreach_sub _ _ _ _ L)as Fail;vm_compute in Fail;intuition discriminate.
Qed.
End QdWS.
Module QdWT.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QnR QdJr QdJs QdJY QdJq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition Yl9D(c:word 64):N:=37-N.log2(w2n c+1).
Lemma Yl9E(c n:word 64):w2n n<=Yct -> (if word_cmp Lower c(n+n2w 192)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->Yl9D(c*n2w 2+n2w 1024)%w<Yl9D c.
Proof.
intros D G. unfold Yct in D.
destruct(word_cmp Lower c(n+n2w 192)%w)eqn:B;[|contradiction].
cbn[word_cmp]in B;rewrite word_lo_w2n in B;apply N.ltb_lt in B.
rewrite sum_value in B by(unfold wrap;change(w2n(n2w 192:word 64))with 192;lia).
change(w2n(n2w 192:word 64))with 192 in B.
assert(E:w2n(c*n2w 2+n2w 1024)%w=w2n c*2+1024).
{ rewrite<-(n2w_w2n c)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
unfold Yl9D;rewrite E.
pose proof(N.log2_le_mono(2*(w2n c+1)) (w2n c*2+1024+1)ltac:(lia))as L.
rewrite N.log2_double in L by lia.
assert(U:N.log2(w2n c+1)<37)by(apply N.log2_lt_pow2;[lia|change(2^37)with 137438953472;lia]).
lia.
Qed.
Eval vm_compute in(Y5a,YWU,receipt_extra).
Definition Yl9F(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with| [_;_;panSem.Val(Word n)]=>w2n n<=Yct|_=>False end.
Lemma Yl9G F:@spec_ok F(strlit "memcpy") (priced(fun _=>YWU)Yl9F).
Proof.
intros ps p sh D s w vs kx kr M V L Shape[X R].
refine(Y78 F _ _ _ D s w vs kx kr M V L Shape _).
rewrite(proj2 scan_code_lookup)in D;injection D as<- <- <-.
destruct vs as[|[[d]|?|? ?] [|[[src]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Shape.
split;[intros k K;apply X;exact(N.le_trans _ _ _ K(YkYc _))|].
intros v u k K I;apply R;[exact(N.le_trans _ _ _ K(YkYc _))|].
cbn[copied]in I;cbn[Yl9F];unfold inside in I;lia.
Qed.
Definition log_specs:specs:=[(strlit "extract_deposit_data",Ye4 Y5a);(strlit "alloc",Ye4 100);(strlit "memeq",priced YbKu(fun _ _=>True)); (strlit "memcpy",priced(fun _=>YWU)Yl9F)].
Lemma log_specs_ok F:@specs_ok F log_specs.
Proof.
apply specs_cons;[exact(Yt8 F _ _ _ _ _ YkYb(YkYY F _ _ _ YkYb))|].
apply specs_cons;[apply YKj|apply specs_cons;[apply YkYL|apply specs_cons;[apply Yl9G|apply specs_nil]]].
Qed.
End QdWT.
Module QdWU.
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
Import QaP QeQ Qay QbM QT QN Qds QrN Qrl QnR QdJr QdJs QdJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWT.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>Yl9D c|_=>0 end.
Definition advance(b n:panSem.v 64):N:=match b,n with|Val(Word x),Val(Word y)=>Yct+1-w2n(x+y)%w|_,_=>0 end.
Definition Yl9H:=Y5a*(Yct+1).
Definition Yl9I:=YWU+Y5a+Yl9H.
Definition money c b n:=Yl9I*potential c+Y5a*advance b n.
Local Opaque Y5a YWU.
Lemma Yl9J b n:advance b n<=Yct+1.
Proof. unfold advance;destruct b as[[x]| |],n as[[y]| |];lia. Qed.
Lemma Yl9K c(b n:word 64):w2n(b+n)%w<=Yct ->Y5a+money c(ValWord b)(ValWord(n+n2w 192)%w)<=money c(ValWord b)(ValWord n).
Proof.
intros R;unfold money;cbn[advance ValWord];rewrite WORD_ADD_ASSOC.
rewrite sum_value by(change(w2n(n2w 192:word 64))with 192;unfold Yct,wrap in*;lia).
change(w2n(n2w 192:word 64))with 192.
assert(L:Y5a*(1+(Yct+1-(w2n(b+n)%w+192)))<=Y5a*(Yct+1-w2n(b+n)%w))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L;lia.
Qed.
Lemma Yl9L c d b n b' n':potential d<potential c ->YWU+Y5a+Y5a*advance b' n' +Yl9I*potential d<=money c b n.
Proof.
intros H;pose proof(N.mul_le_mono_l(N.succ(potential d)) (potential c)Yl9I ltac:(lia))as L.
change(Yl9I*N.succ(potential d)<=Yl9I*potential c)in L;rewrite N.mul_succ_r in L.
pose proof(N.mul_le_mono_l _ _ Y5a(Yl9J b' n')).
unfold money,Yl9I,Yl9H in*;lia.
Qed.
End QdWU.
Module QdWV.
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
Import QaP QeQ Qay QbM QT QN QQ Qds.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QJ QaN QaA QcL QaC.
Lemma path_mapped {F} root(s:state 64 F)p t:mapped s ->reached root s p t ->mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact(YI _ src dst _ E IHR)end.
Qed.
Lemma binding_return_frame {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcX s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v last,eval s e=Some v/\ shape_of v=sh/\ reached root start q(set_var k v s) /\ evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=YcX s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
Fixpoint no_return(p:prog 64):bool:=match p with|Seq a b=>no_return a&&no_return b|If _ a b=>no_return a&&no_return b|Raise _ _=>true|_=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(YiM _ H _ _ _ E)as Bad;contradiction].
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in E.
+injection E as -> <-;exact(IHp1 A _ _ _ L).
+exact(IHp2 B _ _ _ E).
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]in E;try discriminate E.
destruct(negb _)in E;[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat lazymatch type of E with context[match ?q with _=>_ end]=>destruct q in E end;discriminate E.
Qed.
Definition Yl9M:=strlit "out".
Definition marked_copy(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "memcpy")|_=>false end.
Fixpoint Ydbn(p:prog 64):option(prog 64):=if marked_copy p then Some p else match p with|Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(k=Yl9M)then None else Ydbn q|Seq a q=>if no_return a&&framed Yl9M a then Ydbn q else None|_=>None end.
Lemma Yl9N {F} p target:Ydbn p=Some target ->forall root(start s t:state 64 F)ret dest,mapped start ->reached root start p s ->FLOOKUP(locals s)Yl9M=Some dest ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last:state 64 F,mapped u/\ FLOOKUP(locals u)Yl9M=Some dest/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret dest M Path Slot Run;cbn[Ydbn]in Check;match type of Check with(if ?test then _ else _)=_=>destruct test eqn:Test in Check end;try solve[injection Check as<-;exists st,fin;exact(conj(path_mapped _ _ _ _ M Path)(conj Slot Run))];try discriminate.
- destruct(bool_decide _)eqn:Diff;[discriminate|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E&_).
eapply IHp;[exact Check|exact M|exact R| |exact E].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[unfold bool_decide in Diff;destruct(decide _)in Diff;congruence|exact Slot].
- destruct(no_return p1&&framed Yl9M p1)eqn:Fall;[|discriminate].
apply Bool.andb_true_iff in Fall as[N Fr].
destruct(QaA.YdO p1 p2 st fin ret(no_return_sound _ N)Run)as(mid&A&B).
eapply IHp2;[exact Check|exact M|eapply reached_child;[exact Path|eapply seq_right_run;exact A]| |exact B].
rewrite(Ybg Yl9M p1 Fr _ _ _ A Logic.I);exact Slot.
- destruct(bool_decide _)eqn:Diff;[discriminate|].
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E&_).
eapply IHp;[exact Check|exact M|exact R| |exact E].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[unfold bool_decide in Diff;destruct(decide _)in Diff;congruence|exact Slot].
Qed.
Definition Yl9O:=Eval vm_compute in match Ydbn(Yh guestFn_extract_deposit_data)with Some p=>p|None=>panLang.Skip end.
Lemma Yl9P:Ydbn(Yh guestFn_extract_deposit_data)=Some Yl9O.
Proof. vm_compute;reflexivity. Qed.
End QdWV.
Module QdWW.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QJ QdWV Qg3.
Definition Yl9Q:specs:=[(strlit "memcpy",returns copied)].
Lemma Yl9R F:@specs_ok F Yl9Q.
Proof. apply specs_cons;[apply YhwM|apply specs_nil]. Qed.
Lemma Yl9S(d:word 64)w:goes Yl9Q 20 Yl9O[(Yl9M,ValWord d)]w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ _=>True) (fun _ _ _=>w2n d<=Yct).
Proof.
unfold Yl9O,Yl9Q,Yl9M;walk;try exact Logic.I.
match goal with H:copied(Val(Word d)::_)_|- _=>change(inside d 48)in H;unfold inside in H;lia end.
Qed.
Definition deposited(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with|[_;_;Val(Word d)]=>w2n d<=Yct|_=>True end.
Lemma Yl9T F Y5a(Price:@Yb1 F YA(Yh guestFn_extract_deposit_data)Y5a):@spec_ok F(strlit "extract_deposit_data") (priced(fun _=>Y5a)deposited).
Proof.
intros ps p sh Decl s w vs kx kr M V L Shape[X R]r t j E Nt W.
assert(D:FLOOKUP Yi(strlit "extract_deposit_data")=Some([(strlit "data",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_extract_deposit_data,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as<- <- <-.
pose proof(Price s r t j M E Nt W)as Cost.
destruct r as[[]|];try exact(X j Cost).
exists {|wm:=memory t;wg:=fun x=>FLOOKUP(globals t)x|};split;[split;[reflexivity|intros;reflexivity]|apply R;[exact Cost|]].
destruct vs as[|a[|b[|[[d]| |] [|vv rest]]]];try exact Logic.I.
destruct(Yl9N _ _ Yl9P _ _ _ _ _(ValWord d)M(reached_root _ _)ltac:(rewrite L;reflexivity)E)as(u&z&Mu&Dest&Run).
set(ww:={|wm:=memory u;wg:=fun x=>FLOOKUP(globals u)x|}).
assert(Vu:YND u ww)by(split;[reflexivity|intros;reflexivity]).
assert(Env:env_is u[(Yl9M,ValWord d)]).
{ intros x y vv Ax B;cbn[assoc]in Ax;destruct(Yc8 x Yl9M)as[->|];[congruence|discriminate]. }
destruct(Yaz YA Yl9O u)as[i Work].
destruct(@goes_sound F Yl9Q 20(Yl9R F)Yl9O u _ ww 0 _ _ _ _ Mu Env Vu(Yl9S d ww)_ _ _ Run ltac:(discriminate)Work)as(_&_&Paid).
exact Paid.
Qed.
End QdWW.
Module QdWX.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN Qrl QnR QdJr QdJs QdJY QdJq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWT QdWU QdWW.
Definition log_specs:specs:=[(strlit "extract_deposit_data",priced(fun _=>Y5a)deposited);(strlit "alloc",Ye4 100);(strlit "memeq",priced YbKu(fun _ _=>True)); (strlit "memcpy",priced(fun _=>YWU)Yl9F)].
Lemma log_specs_ok F:@specs_ok F log_specs.
Proof.
apply specs_cons;[exact(Yl9T F Y5a(YkYY F _ _ _ YkYb))|].
apply specs_cons;[apply YKj|apply specs_cons;[apply YkYL|apply specs_cons;[apply Yl9G|apply specs_nil]]].
Qed.
Definition log_base:N:=3700.
Definition log_next(c b n:panSem.v 64)(l:env)(_:world)(j:N):Prop:=exists d x y,assoc cap_key l=Some d/\ assoc(strlit "dep")l=Some x/\ assoc(strlit "dep_n")l=Some y/\ j+money d x y<=log_base+money c b n.
Local Opaque YWU Y5a.
Lemma log_go(c b n:panSem.v 64)w:goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",n);(strlit "dep",b)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c b n) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YZe,YUM,YkYZ,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkYd in*;try exact I.
all:unfold log_next,cap_key;eexists _,_,_;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
all:unfold after,log_base in*;try lia.
all:try solve[match goal with H:deposited[_;_;Val(Word(?x+?y)%w)]_|- _<=_+money ?a _ _=>cbn[deposited]in H;pose proof(Yl9K a x y H)as Bound;unfold ValWord in Bound;lia end].
all:try solve[match goal with H:Yl9F[_;_;Val(Word ?len)]_,G:(if word_cmp Lower ?cap _ then _ else _)<>_|- _=>cbn[Yl9F]in H;pose proof(Yl9E cap len H G)as Step;match goal with|- _+money ?d ?x ?y<=_+money ?a ?p ?q=>pose proof(Yl9L a d p q x y ltac:(cbn[potential ValWord];lia));unfold money in*;lia end end].
Qed.
Definition value_at {F}(s:state 64 F):=match FLOOKUP(locals s)cap_key with Some v=>v|None=>ValWord(n2w 137438953472)end.
Definition Yl9U {F}(s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>panSem.RStruct[]end.
Definition balance {F}(s:state 64 F):=money(value_at s) (Yl9U s(strlit "dep")) (Yl9U s(strlit "dep_n")).
Lemma credit_le {F} (s:state 64 F)l c b n:env_is s l ->assoc cap_key l=Some c ->assoc(strlit "dep")l=Some b ->assoc(strlit "dep_n")l=Some n ->balance s<=money c b n.
Proof.
intros A C B Nn;unfold balance,money,value_at,Yl9U;apply N.add_le_mono;apply N.mul_le_mono_l.
- destruct(FLOOKUP _ _)as[x|]eqn:H;[rewrite(A _ _ _ C H);lia|apply N.le_0_l].
- destruct(FLOOKUP _(strlit "dep"))as[x|]eqn:H;[rewrite(A _ _ _ B H)|apply N.le_0_l].
destruct(FLOOKUP _(strlit "dep_n"))as[y|]eqn:J;[rewrite(A _ _ _ Nn J);lia|destruct b as[[z]| |];apply N.le_0_l].
Qed.
Lemma log_row_next {F}(s t:state 64 F)j:mapped s ->evaluate(log_row,s)=(None,t) ->source_work YA log_row s=Some j ->j+balance t<=log_base+balance s.
Proof.
intros M E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YND s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,value_at s);(strlit "dep_n",Yl9U s(strlit "dep_n"));(strlit "dep",Yl9U s(strlit "dep"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(Yc8 x cap_key)as[->|].
- injection D as<-;unfold value_at;now rewrite U.
- destruct(Yc8 x(strlit "dep_n"))as[->|];[injection D as<-;unfold Yl9U;now rewrite U|].
destruct(Yc8 x(strlit "dep"))as[->|];[injection D as<-;unfold Yl9U;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go _ _ _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&x&y&D&X&Y&Pay).
exact(N.le_trans _ _ _(proj1(N.add_le_mono_l _ _ j) (credit_le _ _ _ _ _ Env D X Y))Pay).
Qed.
End QdWX.
Module QdWY.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qay QbM QaP.
Open Scope N_scope.
  Theorem Yl9V {F} charge g body(inv:state 64 F ->N ->Prop)price(credit:state 64 F->N) (fund:forall s n,inv s n->credit s<=n) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall j,source_work charge body(dec_clock s)=Some j ->match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ charge(While g body)+j+m<=n|Some panSem.Break=>False|_=>j<=n+price end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k+(match r with None=>credit t|_=>0 end)<=charge(While g body) +price+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W. pose proof(fund _ _ I)as Fund.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection E as<- <-;injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection E as<- <-;injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try contradiction;try solve[injection E as<- <-;injection W as<-;lia].
all:destruct next as(m&smaller&next&Paid);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;lia.
Qed.
End QdWY.
Module QdWZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "op_dispatch")then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memeq"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"rlp_item"]then 1%nat else O.
Definition reserve(f:funname) :nat:=if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "compute_jumpdests")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"_decode_witness_node_body"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"divmnu";"run_frames";"process_general_purpose_requests";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(mark n b) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(prefix(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End QdWZ.
Module QdWa.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import QdWZ QdOm.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YA p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break|While _ _=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick=>true|_=>false end.
Fixpoint flows(b:Z) (allow:funname->Z) (p:prog 64):Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in(own+Z.min(if is_t x then 200+g else g) (a+h),own+a+c) |If _ x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in(own+Z.min 0(Z.min g h),own+Z.min a c) |Dec _ _ _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0 g,own+a) |While _ q=>let g:=own+Z.min 0(fst(flows b allow q)-b)in(g,if straight q then own else g) |Call k f _=>let g:=own+Z.min 0(allow f-b+match k with Some(_,Some(_,(_,h)))=>Z.min 0(fst(flows b allow h))|_=>0 end)in(g,g) |DecCall _ _ f _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0(allow f-b+Z.min 0 g),own+allow f-b+a) |Tick=>(own-b,own-b) |_=>(own,own)end.
Definition surplus b allow p:=fst(flows b allow p).
Definition reserve_get(table:fmap funname Z)f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(flows b allow q))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& (allow f<=?surplus b allow p).
Definition improve b(a:funname->Z):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->Z:=match n with O=>QdOm.guest_allow|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 5 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 5 a5.
Lemma allowance_ok:List.forallb(ok 5 a5)(functions shadow)=true/\ a5(strlit "main")= -16.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ allow name<=surplus b allow p.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];split;[exact A|apply Z.leb_le,B].
Qed.
Lemma rate_lookup name args p rt:FLOOKUP shadow_table name=Some(args,(p,rt)) ->valid p=true/\ a5 name<=surplus 5 a5 p.
Proof. exact(checked_lookup(functions shadow)5 a5 name args p rt(proj1 allowance_ok)). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=shadow_table ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ a5 name<=surplus 5 a5 p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP shadow_table name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque shadow_table a5 bare evaluate.
End QdWa.
Module QdWb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Import QdWa QMo.
Local Opaque evaluate.
Lemma no_brk {F} p:straight p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIM _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Section Simulation.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->let balance:=(Z.of_N k+5*Z.of_N(clock(snd out))-5*Z.of_N(clock st))%Z in(fst(flows 5 a5 p)<=balance)%Z/\ (fst out=None -> (snd(flows 5 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=shadow_table ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut.
Proof. intros T E;destruct p;try discriminate T.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(clock st=?0);congruence. Qed.
Ltac cash:=unfold paid in*;cbn[fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in intro Nt;try solve[exfalso;apply Nt;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>exfalso;apply Nt;f_equal;exact(tick_exit _ _ _ _ T H)end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end;(split;[|let D:=fresh in intro D;try discriminate D]);repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;lia.
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer bare lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YGj q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer bare lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer bare lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer bare lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer bare lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yam in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer bare lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Ykh]in W;try solve[injection W as<-;cash].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=shadow_table ->source_work bare p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(Ybq bare d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QdWb.
Module QdWc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QhC.
Import QJP Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qfj Qds QrN Qrl QnR QdJs QdJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWX QdWY QdWb.
Definition left {F}(r:option(panSem.result 64))(s:state 64 F):=match r with None=>balance s|_=>0 end.
Definition carries {F}(p:prog 64)(n:N):=forall(s:state 64 F)r t h,mapped s->evaluate(p,s)=(r,t)->r<>Some TimeOut->source_work YA p s=Some h->h+left r t<=n+balance s.
Lemma capacity_window {F} guard base key scale stride byte:Ya9d log_row=Some(byte,indexed_address base key scale) ->nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->0<stride*scale<=32 ->let cost:=YA(While guard log_row)in @carries F(While guard log_row) (cost+YkYe+(cost+log_base)*Yko(stride*scale)).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y5u base key scale stride st).
set(fuel:=fun st=>(cost+log_base)*rank st+balance st).
assert(bound:h+left r t<=cost+YkYe+fuel s).
{ eapply(Yl9V YA guard log_row(fun st k=>mapped st/\ k=fuel st)YkYe balance); [intros st z[_ ->];unfold fuel;lia| |split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt j J.
pose proof(YkYf F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia|exact(QdWb.no_brk log_row eq_refl _ _ B)].
all:destruct(Ya9e _ _ _ _ _ _ read B ltac:(auto))as[val V];destruct(Ya7I _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhI _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhI _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhI _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
pose proof(log_row_next(dec_clock st)u j Map B J)as Pay;change(balance(dec_clock st))with(balance st)in Pay.
assert(L:rank u<rank st).
{ unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ scale p' i'),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya26;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u);split;[unfold fuel;lia|split;[split;[exact(YI _ _ _ _ B Map)|reflexivity]|unfold fuel;fold cost;lia]].
}
unfold fuel in bound;assert(S:rank s<=Yko(stride*scale)).
{ unfold rank,Y5u.
unfold Yko;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
End QdWc.
Module QdWd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj.
Import Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qfj Qds QrN Qrl QnR QdJs QdJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWU QdWX QdWc.
Local Open Scope fmap_scope.
Lemma paid_dec {F} key sh e q n:key<>cap_key ->key<>strlit "dep" ->key<>strlit "dep_n" -> @carries F q n -> @carries F(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Ne Nb Nn Q s r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;cbn[left];lia].
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s)_ _ _ M B Nt J)as P.
unfold left,balance,value_at,Yl9U in*;cbn[set_var set_locals locals]in*;rewrite !FLOOKUP_UPDATE in P;repeat(destruct(decide _)in P;[congruence|]).
destruct(FLOOKUP(locals s)key);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;repeat(destruct(decide _);[congruence|]);lia.
Qed.
Lemma paid_inc {F} x e:x<>cap_key ->x<>strlit "dep" ->x<>strlit "dep_n" ->@carries F(Assign Local x e)(YA(Assign Local x e)).
Proof.
intros N Nb Nn s r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;cbn[left];try lia.
unfold balance,value_at,Yl9U;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[congruence|]);lia.
Qed.
Lemma seq_fee {F} p q a b:@carries F p a->@carries F q b->@carries F(Seq p q)(1+(a+b)).
Proof.
intros P Q s r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ _ M L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+balance s);cbn[left]in*;lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ _ M L ltac:(discriminate)J)as X;cbn[left]in X.
pose proof(Q _ _ _ _(YI _ _ _ _ L M)E Nt Hw).
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+balance s);lia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkYe+(4+log_base)*Yko 8.
Theorem log_loop_work F:@carries F log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.
Theorem row_fee F:@carries F YZe(100+log_extra).
Proof.
assert(P:exists x,@carries F YZe x/\ x<=100+log_extra).
{ eexists;split. - do 4(eapply paid_dec;[discriminate|discriminate|discriminate|]). eapply seq_fee;[apply log_loop_work|apply paid_inc;discriminate]. - vm_compute;discriminate. } destruct P as(x&P&L);intros s r t k M E G W;specialize(P s r t k M E G W);lia.
Qed.
End QdWd.
Module QdWe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN Qrl QnR QdJs QdJY QdKU.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWU QdWX QdWT QdWc QdWd QdWR.
Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*11439+(Yl9I*37+Yl9H).
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=11439 ->Yl9A n s i ->mapped s ->evaluate(YUM,s)=(r,t) ->r<>Some TimeOut ->source_work YA YUM s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YA(While YkYa YZe)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(Ykbu YA YkYa YZe(fun st k=>mapped st/\ exists j,Yl9A n st j/\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map&x&Ix& ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhI(strlit "i")YZe 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(Yl9B st u n x v _ ltac:(lia)Ix G nz B ltac:(auto))as Next;pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);rewrite N.mul_add_distr_l,N.mul_1_r in L0;exists(fuel u(x+1));unfold fuel;fold cost;rewrite<-L0;split;[lia|split;[exact(conj(YI _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,Yl9D;destruct(value_at s)as[[m]| |];lia).
pose proof(Yl9J(Yl9U s(strlit "dep")) (Yl9U s(strlit "dep_n")))as D.
unfold fuel,balance,money in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*11439+(Yl9I*37+Yl9H));unfold Yl9H;nia.
Qed.
Print receipt_extra.
End QdWe.
Module QdWf.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK.
Import QlG QaYv QbY QaX.
Import SiteTracker Qp1 QdWF QdJs.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QdSo.
Import QdWP QdWQ QdWS QdWe Qcn IRBackCapBuilderShift Qfl QZ.
Theorem Yl9W:YjL YUM(4+QdWe.receipt_extra).
Proof.
refine(Ykil 17 _ _ _).
refine(Ya8 _ _ _ Yl97).
intros input ctxt s0 k Sites Late s r t j At M E Nt W.
destruct(Sites Late s r t At E)as(e&bo&st&n&Path&Me&Bo&Slot&Count&Small).
destruct(Yl98 e s Me Path)as(en&Run&G&Mem).
destruct(cursor_at n en s bo st ltac:(rewrite G;exact Bo)ltac:(unfold Yl;rewrite Mem;exact Slot)ltac:(unfold Yl;rewrite Mem;exact Count)ltac:(lia)Run)as(i&Cur).
exact(limited_receipt s t n i r j Small Cur M E Nt W).
Qed.
End QdWf.
Module QdWg.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab QeN Qso Qwq QsZ QPV.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Q7t Qe4.
Import string.
Import Quq QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcg QdJ6 QrN QnR QdJs.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJu QdWe.
Local Opaque QdWe.receipt_extra Ym4 YSV.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Yhi root start YSV.
Theorem checked_paid s c:Ybt C root start(Yh guestFn_process_unchecked_system_transaction)s ->YkYq s=Some c ->Ybt C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkYr C root start _ _ _ _ _ _ YkPg(YkYr C root start _ _ _ _ _ _ QBr.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkUv C _ _ _ root start(fun p n H=>YWd _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
Theorem requests_paid c t:YbZ root start YUM(4+QdWe.receipt_extra) ->Ybt C root start(Yh guestFn_process_checked_system_transaction)c ->YkYp c=Some t ->Ybt C root start YkYZ(200+QdWe.receipt_extra+t).
Proof.
intros Budget S Q.
pose proof(YkUv C _ _ _ root start(fun p n H=>YWd _ _ _ 2 env p n H)env(YkYr C root start _ _ _ _ _ _ YkPh(no_rate C root start)S)_ _ _ Q)as Tail.
pose proof(Yri C root start YUM _ ltac:(vm_compute;reflexivity)Budget)as Loop.
assert(Alloc:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->Ybt C root start body 84).
{ intros ps body rt D;rewrite QBr.alloc_decl in D;injection D as _<- _;apply alloc_paid. }
refine(Y1S _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(YkUt _ _ _ _ _ _ _ _ _ _ Alloc(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_seq _ _ _ _ _ _ _ Loop Tail))))))))_).
repeat match goal with|-context[YA ?p]=>let v:=eval vm_compute in(YA p)in change(YA p)with v end;lia.
Qed.
End Price.
End QdWg.
Module QdWh.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN Qrl QnR QdJr QdJs QdJY QdJq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWT.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>Yl9D c|_=>0 end.
Definition log_base:N:=Y5a+10000.
Definition log_next(c:panSem.v 64)(l:env)(_:world)(j:N):Prop:=exists d,assoc cap_key l=Some d/\ j+YWU*potential d<=log_base+YWU*potential c.
Local Opaque YWU Y5a.
Lemma log_go(c len:panSem.v 64)w:goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",len)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YZe,YUM,YkYZ,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkYd in*;try exact I.
all:try(unfold log_next,cap_key;eexists;split;[reflexivity|]).
all:try(unfold after,log_base in*;lia).
all:lazymatch goal with H:Yl9F[_;_;Val(Word ?n)]_,G:(if word_cmp Lower ?c _ then _ else _)<>_|- _=>cbn[Yl9F]in H;pose proof(Yl9E c n H G)as Step;pose proof(N.mul_le_mono_l(N.succ(Yl9D(c*n2w 2+n2w 1024)%w)) (Yl9D c)YWU ltac:(lia))as Less;rewrite N.mul_succ_r in Less;cbn[potential];unfold after,log_base in*;lia end.
Qed.
Definition slot {F} (s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end.
Definition has_cap {F} (s:state 64 F)c:=forall u,FLOOKUP(locals s)cap_key=Some u ->u=c.
Lemma slot_cap {F}(s:state 64 F):has_cap s(slot s cap_key).
Proof. intros u H;unfold slot;now rewrite H. Qed.
Lemma log_row_next {F}(s t:state 64 F)c j:mapped s ->has_cap s c ->evaluate(log_row,s)=(None,t) ->source_work YA log_row s=Some j ->exists d,has_cap t d/\ j+YWU*potential d<=log_base+YWU*potential c.
Proof.
intros M A E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YND s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,c);(strlit "dep_n",slot s(strlit "dep_n"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(Yc8 x cap_key)as[->|].
- injection D as<-;exact(A u U).
- destruct(Yc8 x(strlit "dep_n"))as[->|];[injection D as<-;unfold slot;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go c _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&D&Pay). exists d;split;[intros z Z;exact(Env _ _ _ D Z)|exact Pay].
Qed.
End QdWh.
Module QdWi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QhC.
Import QJP Qbn Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qbn Qfj Qds QrN Qrl QnR QdJs QdJY Qa4x QdKU.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWh QdWT Qa8.
Lemma capacity_window {F} guard base key scale stride byte:Ya9d log_row=Some(byte,indexed_address base key scale) ->nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->0<stride*scale<=32 ->let cost:=YA(While guard log_row)in @Yb1 F YA(While guard log_row) (cost+YkYe+(cost+log_base)*Yko(stride*scale)+YWU*37).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y5u base key scale stride st).
set(fuel:=fun st c=>(cost+log_base)*rank st+YWU*potential c).
assert(bound:h<=cost+YkYe+fuel s(slot s cap_key)).
{ eapply(Ykbu YA guard log_row(fun st k=>mapped st/\exists c,has_cap st c/\ k=fuel st c)YkYe); [|split;[exact M|exists(slot s cap_key);split;[apply slot_cap|reflexivity]]|exact E|exact good|exact W].
intros st k v res u[Map[c[A0 ->]]]G nz clk B nt j J.
pose proof(YkYf F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia].
all:destruct(Ya9e _ _ _ _ _ _ read B ltac:(auto))as[val V];destruct(Ya7I _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhI _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhI _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhI _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
destruct(log_row_next(dec_clock st)u c j Map A0 B J)as(d&Cap&Pay).
assert(L:rank u<rank st).
{ unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ scale p' i'),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya26;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u d);split;[unfold fuel;lia|split;[split;[exact(YI _ _ _ _ B Map)|exists d;auto]|unfold fuel;fold cost;lia]].
}
assert(C:potential(slot s cap_key)<=37)by(unfold potential,Yl9D;destruct(slot s cap_key)as[[m]| |];lia).
unfold fuel in bound;assert(S:rank s<=Yko(stride*scale)).
{ unfold rank,Y5u.
unfold Yko;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkYe+(4+log_base)*Yko 8+YWU*37.
Theorem log_loop_work F:@Yb1 F YA log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.
Definition row_quote:option N:=normal_quote_using(fun _ _=>Some log_extra) (fun _=>None)YZe.
Definition receipt_price:N:=Eval vm_compute in match row_quote with Some n=>n|None=>0 end.
Lemma receipt_checked:row_quote=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_row_work F:@Yb1 F YA YZe receipt_price.
Proof.
refine(@YCj F(fun _ _=>Some log_extra) (fun _=>None)_ YZe receipt_price _ receipt_checked);[intros f args p sh k D H;discriminate H|].
pose proof(log_loop_work F)as W;rewrite(proj2 loop_shapes)in W.
unfold YZe,YUM,YkYZ,Yh;cbn[guestFn_process_general_purpose_requests body loop_obligations];repeat split.
intros extra E;injection E as<-;exact W.
Qed.
Definition receipt_extra:N:=Eval vm_compute in(4+receipt_price)*Yko 8.
Theorem receipt_loop_work F:@Yb1 F YA YUM(4+receipt_extra).
Proof.
rewrite(proj1 loop_shapes);exact(@YamR F YkYa YZe(strlit "rp") (strlit "i")8 1 false receipt_price eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate) (receipt_row_work F)).
Qed.
Eval vm_compute in receipt_extra.
End QdWi.
Module QdWj.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab Qaw Qcy Qb6 QeN Qso Qwq QsZ QPV.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcn QcR Q7t Qe4.
Import string.
Import Quq QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcg Qff QdJ6 QrN QnR QdJs.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJu QdWi.
Local Opaque QdWi.receipt_extra Ym4 YSV.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Yhi root start YSV.
Theorem checked_paid s c:Ybt C root start(Yh guestFn_process_unchecked_system_transaction)s ->YkYq s=Some c ->Ybt C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkYr C root start _ _ _ _ _ _ YkPg(YkYr C root start _ _ _ _ _ _ QBr.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkUv C _ _ _ root start(fun p n H=>YWd _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
Theorem requests_paid c t:Ybt C root start(Yh guestFn_process_checked_system_transaction)c ->YkYp c=Some t ->Ybt C root start YkYZ(200+QdWi.receipt_extra+t).
Proof.
intros S Q.
pose proof(YkUv C _ _ _ root start(fun p n H=>YWd _ _ _ 2 env p n H)env(YkYr C root start _ _ _ _ _ _ YkPh(no_rate C root start)S)_ _ _ Q)as Tail.
pose proof(Yri C root start YUM _ ltac:(vm_compute;reflexivity) (Ydr root start _ _(receipt_loop_work F)))as Loop.
assert(Alloc:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->Ybt C root start body 84).
{ intros ps body rt D;rewrite QBr.alloc_decl in D;injection D as _<- _;apply alloc_paid. }
refine(Y1S _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(YkUt _ _ _ _ _ _ _ _ _ _ Alloc(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_seq _ _ _ _ _ _ _ Loop Tail))))))))_).
repeat match goal with|-context[YA ?p]=>let v:=eval vm_compute in(YA p)in change(YA p)with v end;lia.
Qed.
End Price.
Theorem requests_rated_small C s c t:Yyx C(Yh guestFn_process_unchecked_system_transaction)s ->YkYq s=Some c ->YkYp c=Some t ->phase_ok Requests(200+QdWi.receipt_extra+t+C*2952790018).
Proof.
intros S Qc Qt;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _ covered_table S))).
intros input ctxt s0 k((D&Facts) & (Env&Sys)).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _(requests_paid C _ _ Env c t(checked_paid C _ _ Env s c Sys Qc)Qt)u r z j At Mu(YkYh _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(room_cap u));lia.
Qed.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5 QyK.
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
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qaw Qti QmH QEL QRP QFF QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 Qcs3 QPI QuY QSB Qcsy Qcss QvG QHx QzJ QkV.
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
Import QN QaM QqO QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QuY Qaw QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QkV QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QTi QTO QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import Q6K Q1J QKn Qc3y QkV QUh QyK Q5d QcvR QTi.
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal Qaw QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv Qcn QcR QdDl Qd9S Qcy Qb6 QdDm QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy QFv Qcg Qff QdPO Qjq QjS Qfl QdPV QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb Qcy QdPc QdJs QdJu.
Import QdPd.
Definition requests_price:N:=Eval vm_compute in 200+QdWi.receipt_extra+requests_tail+heap_rate*2952790018.
Lemma requests_price_is:200+QdWi.receipt_extra+requests_tail+heap_rate*2952790018=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjL YFC YE1 ->YK2 ->YktK ->YktJ ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small heap_rate system_flat requests_checked requests_tail(system_paid G Bl M B) (some_value _ _(proj1 YktN)) (some_value _ _(proj2 YktN))).
Qed.
End QdWj.
Module QdWk.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdOj QdOo QdSP QdSd QdT4 QrL QFv Qjq FrameIterationWork QJ.
Open Scope N_scope.
Import QtQ QdW0 QdW6 QdWC QdLd QtY QdWD QPL QRW QdWE QyO QdWj QdPd QdPc.
Definition Yl9X:=replaced(replaced(replaced(replaced(replaced(replaced(replaced(Yl8Q log_block_price)Attempt Yl8x)Oversized Yl7p)Main(Yl7m+main_tail_fixed))PayloadTrie trie_price)Header payload_price)StateRoot paid_root_price)Requests QdWj.requests_price.
Theorem Yl9Y p:YMp p ->Certificate(YYf baselineSubmission(QdOj.clock_quote(Ykp5(YhyQ p)))) (finite(QdOj.clock_quote(Ykp5(YhyQ p)))).
Proof.
intros H;apply QdOj.clock_certificate;intros input gas out events src covered.
apply Ykp6;exact(YhyU p H input gas out events src covered).
Qed.
Lemma Yl9Z:YmP YR YFC YE1.
Proof.
apply Ykin;unfold launch_codes.
repeat(apply List.Forall_cons;[cbn[fst snd]|]);[| | | | | |apply List.Forall_nil].
- exact create_covered.
- exact call_covered.
- exact callcode_covered.
- exact delegatecall_covered.
- exact create2_covered.
- exact staticcall_covered.
Qed.
End QdWk.
Module QdWl.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdQC QdQq QdSP QdQm QdSc QdSd QdT4 QdTR QFv FrameIterationWork QJ QcR Qej.
Open Scope N_scope.
Import QdW0 QdW6 QdWC QdWE QyO QdWj QdPd QdPc QdQB QdWk Qzt.
Definition Yl9a:=replaced Yl9X StateRoot YkdP.
Theorem Yl9b:YMp Yl9a.
Proof.
refine(YEK _ _ _ _ YkdR).
refine(YEK _ _ _ _(QdWj.requests_phase(Ykrv Yl9Z Yl16)sharp_blob_price Ykvm Ykvk)).
refine(YEK _ _ _ _ paid_root_phase).
refine(YEK _ _ _ _ sharp_header_phase).
refine(YEK _ _ _ _ sharp_trie_phase).
refine(YEK _ _ _ _(proj2 startup_phases)).
refine(YEK _ _ _ _(proj1 startup_phases)).
refine(YEK _ _ _ _ Yl8y).
refine(Yl8R log_block_price YkyZ(withdrawal_phase Ycn Yei)log_block_closed Yl9Z Yl16 sharp_blob_price).
Qed.
End QdWl.
Module QdWm.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdOj QdOo QdSP QdSd FrameIterationWork QJ.
Open Scope N_scope.
Import QdPc QdWl Qzw.
Definition Yl9c:=replaced Yl9a StateRoot YkdS.
Lemma Yl9d:YMp Yl9c.
Proof. exact(YEK _ _ _ Yl9b YkdU). Qed.
Definition account_quote:=QdOj.clock_quote(Ykp5(YhyQ Yl9c)).
Definition account_bound:N:=8447091741329670431835062828708188421.
Example account_checked:account_quote=account_bound.
Proof. vm_compute;reflexivity. Qed.
End QdWm.
Module QdWn.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qak Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QAZ QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 Qjq Qdx Qcg QsL Qoq.
Open Scope N_scope.
Import ListNotations.
Import QrL Qsp QFv QGP QKa QeW Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLu QsT Qsa QKA QLv QLy QLf QCZ QLl QDY.
Definition joint_frames_total:N:=Eval vm_compute in ledger_total 98 Ykjv revert_exit Yz9(Yz9+98).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt lean_rate Yae sys(Yh guestFn_run_frames)joint_frames_total).
Theorem joint_frames:YkR Yfd ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt lean_rate Yae sys(Yh guestFn_run_frames) (ledger_total 98 Ykjv revert_exit Yz9(Yz9+98)))).
refine(hot_frames_from lean_rate Ykjv revert_exit _ _(done_rate G) (revert_dear YwR G));vm_compute;discriminate.
Qed.
  Theorem joint_frames_hold:YjL YFC YE1 ->YK2 ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(YkhR(Ykgz YR _ _ A)C)). Qed.
Lemma Yl9e {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt lean_rate root start p n ->Ybt tx_rate root start p n.
Proof. intros Ok R s At M H;exact(YGH lean_rate tx_rate s p n ltac:(vm_compute;discriminate)Ok M H(R s At M H)). Qed.
Theorem tx_frame_seed:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yae sys ->Ybt tx_rate Yae sys(Yh guestFn_run_frames)joint_frames_total) /\ Ybt tx_rate QG.entry_call start(Yh guestFn_set_delegation)YkgP).
Proof.
intros A C;refine(Ya8 _ _ _(Yab _ _(joint_frames_hold A C)(delegation_paid_lower(YkhS(Ykgz(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R&D);split.
- intros sys Root;refine(Yl9e _ _ _ _ _(R sys Root));vm_compute;reflexivity.
- refine(Yl9e _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
End QdWn.
Module QdWo.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qak Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qa2 Qjq Qdx Qcg QsL Qoq QlB.
Open Scope N_scope.
Import ListNotations.
Import Qnv QrL Qsp QFv QGP QKa QeW Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLu QtF.
Definition joint_frames_total:N:=Eval vm_compute in ledger_total 98 YkeV Ykhi Yz9(Yz9+98).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt heap_rate Yae sys(Yh guestFn_run_frames)joint_frames_total).
Theorem joint_frames:YkR Yfd ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt round_rate Yae sys(Yh guestFn_run_frames) (ledger_total 98 YkeV Ykhi Yz9(Yz9+98)))).
refine(hot_frames_from round_rate YkeV Ykhi _ _(Ykjr G) (Ykhj G));vm_compute;discriminate.
Qed.
  Theorem joint_frames_hold:YjL YFC YE1 ->YK2 ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(YkhR(Ykgz YR _ _ A)C)). Qed.
End QdWo.
Module QdWp.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qsj QlT Qyj QFF QaW QSB QvG.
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
Import QN QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QaW QWA QPM Qb1J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QdOu QdOv QdOt QdOy Qcg QdOx QdPO Qfl QbY QFv QdPb QdSd QdW4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjj Ysn message_rows row_table row_price row_quote YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy del_paid_price deep_quote.
End Transaction.
End QdWp.
Module QdWq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Import SourceSemantics.
Import Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import QQ Qao Qay Qbx FrameIterationWork QJ QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcz Qcg Qvu.
Open Scope N_scope.
Import QbM QBP QAf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qwc QhT.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:YbZ root start(Yh guestFn_ws_storage_root_of)a ->YbZ root start(Yh guestFn_memeq)n ->Ybt C root start read_rest m ->m<=b+56*C ->YA read_rest+(n+100)<=b ->Ybt C root start YQS(YA YQS+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(YkgQ C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]read_rest)(YA YQS+(a+b))).
refine(YkgR C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(Yte _ _ _ _ _ _ _ M En root_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(Yte _ _ _ _ _ _ _ M En root_code)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start read_rest _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in*.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
intros r t k E good W;destruct(Rest u Ru Mu Hu r t k E good W)as(P&Y);split;[nia|exact Y]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w& ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=YA read_rest+(n+(b-(YA read_rest+n))))by lia;rewrite Small'.
change(YkgQ C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(YA read_rest+(n+(b-(YA read_rest+n))))).
refine(YkgR C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(Yte _ _ _ _ _ _ _ Mu En1 Ykbo)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(Yte _ _ _ _ _ _ _ Mu En1 Ykbo)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs&X&L&_);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),QrN.YhwR in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _.
split;reflexivity. }
pose proof(Ykbm _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(YkgT C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1) (panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1&X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with|-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity)end;lia.
Qed.
End Read.
Definition rest_quote:=Qff.paid_quote(YaI Yma)ws_layers read_rest.
Eval vm_compute in rest_quote.
End QdWq.
Module QdWr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import Qao Qay Qbx FrameIterationWork QJ QbM.
Import QaM QkT Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QAf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qwc QvJ QhT QCZ QdWq.
Definition read_flat:=(Yrk Yma(Yh guestFn_ws_storage_root_of),YaI Yma(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YA read_rest+(n+100))(m-56*C)in Some(YA YQS+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(full_rate C)no_mark 60 Yg6.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:Qff.YcM witness_rate root start(Qff.Ybh ws_layers).
Hypothesis Dec:YaW root start YYI.
Lemma entry_env:Yhi root start(YaI Yma).
Proof. exact(YkgD root start[YYI](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ybt C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ybt C root start YQS n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(read_paid root start C a m r _(YTh root start Yma entry_env _ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QrN.YhwR Q2).
intros s R M H;refine(YGH witness_rate C s read_rest r Rc _ M H _);[vm_compute;reflexivity|].
exact(Qff.paid_quote_ok _ _ _ _ _ _ _ entry_env Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->Ybt C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ybt C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"YQS. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yrk Yma)(YaI Yma)rate no_mark 60 p=Some n ->Ybt C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yrk Yma)(YaI Yma)rate no_mark root start(YTh root start Yma entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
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
Theorem entry_rate_ok n:entry_rate C=Some n ->Ybt C root start Yg6 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition Yl9f:N:=87000000000000.
Eval vm_compute in entry_rate Yl9f.
End QdWr.
Module QdWs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import Qay FrameIterationWork QJ QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM Qgc QAf.
Import QpK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QhT QdWr Qwc QvJ.
Definition economical_price:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate witness_rate with Some n=>n=?economical_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Theorem economical_rate:covered_starts(fun _ _ s0 k=>Ybt witness_rate QG.entry_call(set_clock k s0)Yg6 economical_price).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkOD ws_environment));intros input ctxt s0 k(D&Env).
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)witness_rate(N.le_refl _)Env _ _ Q).
intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End QdWs.
Module QdWt.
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
Import QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc.
Import Qj2 QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPt QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdTj Qcz Q8E QdWs.
  Definition scan_byte:N:=30000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:YA outer_loop+row_cost economical_price 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost economical_price n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(YA outer_loop+row_cost 0 0).
revert H;generalize((YA outer_loop+row_cost economical_price 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 economical_price ->YdR C z Ybf(scan_base+scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YWJ C z _ _ _(YkvD C z economical_price tx out m 1747626 M H Pay Ts Slot Cell _)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QdWt.
Module QdWu.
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
Import QT QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Quc Qak Qaf QCZ QdPx QdPy QdPz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdQ0 QdTk QdWt QdWs QvJ Qcz.
Definition tx_rate:N:=7000000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YRn scan_base.
Lemma builder_add d:YRn(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YRn scan_base);unfold YRn.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->forall d,(forall z,reached Yae sys Ybf z ->room sys<=room z+d) ->Ybt tx_rate Yae sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(YkvS Ycn Yei) (Yab _ _(YkvQ Ycn Yei)(Yab _ _(transaction_delta Ycn Yei)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR tx_rate s YhQ(fixed_builder+scan_byte*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YGH witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YlS _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdWu.
Module QdWv.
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
Import QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc.
Import Qj2 QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPt QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdTj Qcz QhT Q8E.
  Definition scan_byte:N:=30000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:YA outer_loop+row_cost YkgU 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost YkgU n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(YA outer_loop+row_cost 0 0).
revert H;generalize((YA outer_loop+row_cost YkgU 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 YkgU ->YdR C z Ybf(scan_base+scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YWJ C z _ _ _(YkvD C z YkgU tx out m 1747626 M H Pay Ts Slot Cell _)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QdWv.
Module QdWw.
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
Import QT QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Quc Qak Qaf QCZ QdPx QdPy QdPz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdQ0 QdTk QdWv Qcz.
Definition fixed_builder:N:=Eval vm_compute in YRn scan_base.
Lemma builder_add d:YRn(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YRn scan_base);unfold YRn.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->forall d,(forall z,reached Yae sys Ybf z ->room sys<=room z+d) ->Ybt YkvT Yae sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(YkvS Ycn Yei) (Yab _ _(YkvQ Ycn Yei)(Yab _ _(transaction_delta Ycn Yei)YkgV))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR YkvT s YhQ(fixed_builder+scan_byte*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YGH storage_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta storage_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YlS _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdWw.
Module QdWx.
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
Import Qat Qa9 QaQ QaM Qcv QJ Qab QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg Qff QdPO Qfl QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu.
Definition pivot(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "incorporate_tx_into_block") |_=>false end.
Section Surcharge.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=match p with|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a) (if has_loop pivot a then plain b else surcharge b)) |Dec _ _ _ b=>plus(Some(YA p))(surcharge b) |DecCall key sh f args b=>plus(Some(YA p))(plus(match YkUu prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b)) |panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YA p+flat)else None|_=>None end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis plain_ok:forall p n,plain p=Some n ->Ybt C root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Hypothesis body_ok:Ybt C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ybt C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply plus_some in Q as(x&y& [= <-] &Q& ->).
eapply Y1S;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply Y1S;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+eapply Y1S;[exact(paid_seq C _ _ _ _ _ _(plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply Y1S;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUt C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qvu.YkUx C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End QdWx.
Module QdWy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qak Qcv Qki QeN Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Definition absent:=excludes_site tail_mark YqY.
Fixpoint follows_scan(p:prog 64):bool:=if absent p then true else match p with|Seq a b=> (absent a||floor_ok b) &&follows_scan a&&follows_scan b|Dec _ _ _ a=>follows_scan a|DecCall _ _ f _ a=>YqY f&&follows_scan a|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "incorporate_tx_into_block") ||bool_decide(f=strlit "update_builder_from_tx") |_=>false end.
Lemma Yl9g:follows_scan Yae=true/\ follows_scan(Yh guestFn_incorporate_tx_into_block)=true/\ follows_scan(Yh guestFn_update_builder_from_tx)=true/\ floor_ok Ybf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition finishes {F} n p(s:state 64 F):Prop:=exists r t,evaluate(p,s)=(r,t) /\resumes r=true/\(has_heap t ->n<=room t).
Lemma Yl9h {F} n p(s:state 64 F)q u:mapped s ->child_run p s q u ->absent q=false ->follows_scan p=true ->finishes n p s ->follows_scan q=true/\finishes n q u.
Proof.
intros M Run A.
assert(B:absent p=false).
{ destruct(absent p)eqn:E;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)p s q u(proj1 M)Run E)as D.
unfold absent in A;congruence. }
destruct Run;cbn[follows_scan];rewrite B;intro Ch;try discriminate Ch;intros(r&t&E&R&K);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- rewrite H,H0 in E;destruct(bool_decide _)eqn:D in E;[|injection E as<- <-;discriminate R].
split;[exact Ch|]. lazymatch type of E with context[evaluate(?b,?u)]=>destruct(evaluate(b,u))as[a w]eqn:Ex end;injection E as<- <-.
exists a,w;split;[exact Ex|split;[exact R|exact K]].
- rewrite A in Ch;cbn[orb]in Ch;apply Bool.andb_true_iff in Ch as[D _];apply Bool.andb_true_iff in D as[Fl P].
split;[exact P|]. destruct(evaluate(p,s))as[[a|]w]eqn:L.
+injection E as<- <-;exists(Some a),w;auto.
+exists None,w;split;[exact L|split;[reflexivity|]].
intro H;destruct(YdS q w t r Fl(YI _ _ _ _ L M)H E R)as[Lt Ht];exact(N.le_trans _ _ _(K Ht)Lt).
- apply Bool.andb_true_iff in Ch as[_ Q];rewrite H in E;split;[exact Q|exists r,t;auto].
- destruct kind as[[[d|][h|]]|];try discriminate Ch.
destruct H as(vs&V&L&T).
split.
+apply Bool.orb_true_iff in Ch;unfold lookup_code in L;rewrite(proj1 M)in L.
destruct Ch as[C|C];apply bool_decide_spec in C;subst f.
*rewrite incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact(proj1(proj2 Yl9g))|discriminate].
*rewrite builder_decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact(proj1(proj2(proj2 Yl9g)))|discriminate].
+rewrite V,L,(proj2(N.eqb_neq _ _)T)in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[a|]w]eqn:X;[destruct a|];cbn beta iota in E;repeat match type of E with context[if ?b then _ else _]=>destruct b end;injection E as<- <-;try discriminate R;solve[eexists;exists w;split;[exact X|split;[reflexivity|exact K]]].
- apply Bool.andb_true_iff in Ch as[D _].
pose proof(YeI tail_mark YqY(proj1 tail_scope)s f args body ls rt(proj1 M)H D)as X.
unfold absent in A;congruence.
- destruct dst;discriminate Ch.
- apply Bool.andb_true_iff in Ch as[_ Q];split;[exact Q|].
destruct H as(vs&V&L&T).
rewrite V,L,(proj2(N.eqb_neq _ _)T)in E;rewrite ?fix_clock_evaluate,H0 in E.
destruct(_&&_)%bool in E;[|injection E as<- <-;discriminate R].
lazymatch type of E with context[evaluate(?b,?u)]=>destruct(evaluate(b,u))as[a w]eqn:Ex end;injection E as<- <-.
exists a,w;split;[exact Ex|split;[exact R|exact K]].
Qed.
Import Qac Qet Qff Qad.
Theorem Yl9i {F} (s z t:state 64 F)r:mapped s ->reached Yae s Ybf z ->evaluate(Yae,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YoG;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yae s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 Yl9g)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yl9h _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YdS _ _ _ _(proj2(proj2(proj2 Yl9g))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End QdWy.
Module QdWz.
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
Import Qat Qa9 QaQ QaM Qcv QJ Qab QQ Qak QvP Qh5.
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
Import Qsj QlT Qyj QFF QaW QSB QvG.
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
Import QN QQ QaM QcJ Qak QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM Qak QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 Qao QaP.
Import QaX QaW QWA QPM Qb1J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QdOu QdOv QdOt QdOy Qcg Qff QdOx QdPO Qfl Qak QbY QFv QdPb QdSd QdW4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5 QdWo.
Import QdWp QdWw Qvu QdWx.
Definition merge_exit:prog 64:=Seq YbgB(panLang.Return(panLang.Const(words.n2w 0))).
Definition Yl9j:N:=Eval vm_compute in match row_price[] (Yjj Yksz) []merge_exit with Some n=>n|None=>0 end.
Definition Yl9k:N:=Eval vm_compute in 1+(YA Ybb+(fixed_builder+0)+Yl9j).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::message_rows).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj Yksz)pre_seed chain_names with Some l=>l|None=>[]end.
Lemma pre_rows_are:row_table[] (Yjj Yksz)pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Definition pre_plain:=deep_quote Ykq6 del_paid_price(YJX tx_loops(Yjj Yksz)) (Yjj Yksz) (Ybh pre_rows)400%nat.
Definition pre_quote:=surcharge Yl9k pre_plain(Yjj Yksz) (Ybh pre_rows).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjj Ysn message_rows row_table row_price row_quote YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy del_paid_price deep_quote.
End Transaction.
Example tx_floor_ok:floor_ok Yae=true.
Proof. vm_compute;reflexivity. Qed.
End QdWz.
Module QdX0.
Import Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QlC QB0 QcP Qzj QZ Qaa Qau.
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
Import QUQ QWk.
Import QmO QdO QEc QtP QcP.
Import Qaa Qb9 Qc1 QpH Qd3 QQj Qu9 QCc QuJ Qcv QbU QWc QPv QqU QmH QBj QcD Qn9 QlO QtM QVm QUK QBs QqH Qlq QFn QAW Qb5 Qzj QdB QV2 Qyq QBD Qa9 QEj QJ9 Qla QKs QTs QB0 QlC QaD Qev Qas QeN QT Qb3 Qan Qht QzC QCP Qba QnJ Qai Qab QGa QN Qau QG Qaz QvS QdZ Qat QZ QaT QaJ QU Qae QWD Qco4 QJ QbR QfA QGs Qd0o Qd0p.
Open Scope N_scope.
Import Q7Z QdPR QdPS.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import QZ Qa9 Qau Qae QaJ QaQ.
Lemma count_kept {F}(x y:state 64 F)hp row:Ybl x hp row ->Ycf(YV row)x y ->Yl y(Yo row)24=Yl x(Yo row)24.
Proof.
intros(_&_&_&_&_&_&_&End&pos&next&live&slots& ((A&B&_) &_) &_)Keep.
apply(Keep _ 88 _(or_introl(conj eq_refl eq_refl))).
pose proof(w2n_lt hp);unfold YD;rewrite Yq by lia;lia.
Qed.
Definition Yl9l(b s:S)tx:Prop:=exists mid tab,reached Ybb b Ybf mid/\ FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) /\ Yl mid tx 32=panSem.Word tab/\Yl s tx 32=panSem.Word tab/\ Yl s tab 24=Yl mid tab 24.
Theorem Yl9m Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX(Q:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) ->YzB b ->YrP sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Yb7 b tx ->named_storage_index_covered b initialX ->Yc3 b bs tx buf arr msg owns initialX ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 initialX origin b hp registry regions packet/\YgV b hp dir registry regions initialX/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymv tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybb,b)=(None,final) ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c len) ->Ydp b dir(Ymo Q) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->w2n bs+80<=w2n bo ->YHe sys bs arr(YxA bs prev)Inner ->memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx -> (forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys b/\(forall c k,YV q c k ->Q c k)) ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->forall s,reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->Yl9l b s tx.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros InputOrder Sponge DirFloor Words Each Limit0 End0 Carry BsBo Registry Dom Byte Snap Targets CellName LogName BufferName.
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
pose proof OldCache as(h&Ptr&_).
pose proof(YizF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words Each Limit0 End0 Carry)as(Finished&EarlyB).
intros s Site Fe.
destruct Finished as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yj s=Yj last)by exact(eq_trans Fe Eq).
exists mid,(Yo outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yl(Yj s)tx 32=panSem.Word(Yo outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yl(Yj s)(Yo outer)24=Yl mid(Yo outer)24);rewrite Fin.
exact(count_kept mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
Qed.
End QdX0.
Module QdX1.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QlC QB0 Qaa Qau.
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
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QG Qaz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QlC QB0 Qau.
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
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QBs QCc Qlq QN Qat QG Qaz QAW Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QWD QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z.
Open Scope N_scope.
Import QUM Qcnz QdPT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import QdX0.
Theorem Yl9n packet input ctxt s0 fuel(sys en b final s:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->exists tx,Yl9l b s tx/\exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Run Late Site Fe NibOrder Sponge PL Key BO Bound BA Prior Sites Cached.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,YGN Inner c l ->forall p k,Private p k ->YU c l p k).
{ intros c l(q&Iq&Seg)p k Part.
destruct(Installed q Iq)as((_&Sep&_) &_).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX(YGN Inner)Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
set(Q:=YGN Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l)).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &_).
apply(YWH en b dir(Yij c l)Frame).
exact(YisD en dir(Yij c l)tx(Transfer _(proj2(proj2(Pos c l Seg))))). }
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0(q&Iq&Seg).
destruct(Installed q Iq)as((_&_&Away) &_).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
assert(Carry:forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(YUJ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len Tabs(Watch c len J)(ReadsB c len J)). }
assert(Targets:forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys b/\(forall c k,YV q c k ->Q c k)).
{ intros q Iq _;split.
- intros c k a Seg Cell;exact(Keep c k a(ex_intro _ q(conj Iq Seg))Cell).
- intros c k Seg;exists q;auto. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
exists tx.
split.
exact(Yl9m Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P ltac:(lia)Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run NibOrder Sponge ltac:(lia)Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
exact(YksH Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P ltac:(lia)Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run NibOrder Sponge ltac:(lia)Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
Qed.
End QdX1.
Module QdX2.
Import QaX QaCs.
Import Qem QeN Qso Qwq QsZ QPV QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal QbM.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ Qaf Qef.
Import SiteTracker.
Import QiN QZ QaQ.
Import QG QbX QaM Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import Qaf QZ Qab QaM QaX QaQ Qat QaCs.
Import QN QT QJ Qem QeN Qso Qwq QsZ QPV QdJH Qfl.
Import QbY QdJG QdJI Qhj FrameIterationWork QG.
Import QU QQ ProtectedGlobal QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ Qaf.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QG QbX QaM.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QZ QJ Qaf QQ QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 QaT Qat QU QJ Qef.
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
Import QN QT QU QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP QZ.
Import QaZ Qkb Qa9 Qat QaT QaX QJ.
Import Qe0 Qb9j Qb9h Qb9f Qwm QpZ QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZ Qb9i QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdX0 QdPP Qb9j.
Lemma Yl9o {F}(initial:state 64 F)owns bs ts arr others Src bw ow m:mapped initial ->forall off s t,List.In off YT1 ->reached QG.entry_call initial(Yy3 off)s ->seeded owns bs ts arr others Src bw ow s/\Yl s ow 24=panSem.Word m ->evaluate(Yy3 off,s)=(None,t) ->seeded owns bs ts arr others Src bw ow t/\Yl t ow 24=panSem.Word m.
Proof.
intros M off s t I At[Seed Cell]Run;split;[exact(Yks4 initial owns bs ts arr others Src bw ow M off s t I At Seed Run)|].
destruct Seed as(hp&old&T&_&Co&_).
destruct(YkiG off I)as(b&x&Ib&Ob&Ix&Ox&Wd&Ne).
destruct(Yf3j initial s t hp owns bs ts arr old others off b x M At Ib Ob Ix Ox Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
destruct(Yf3P s hp owns bs ts arr old others ow T Co)as(q&J&Eq&Ready).
rewrite<-Eq in Cell|-*;rewrite<-Cell;apply(count_kept s t hp q Ready).
intros p k addr Segment W;refine(Keep p k addr _ W).
right;exists q;split;[rewrite !List.in_app_iff;tauto|exact Segment].
Qed.
Theorem Yl9p {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow m:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow ->Yl x ow 24=panSem.Word m ->outer_entries x(w2n m).
Proof.
intros M At T S Count;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u v Ru Ev.
assert(Ps:Yki5 merge_stage=true)by(vm_compute;reflexivity).
destruct(Yki9 x merge_stage u Cx Ps Ru)as[L|(site&c&args&ls&rt&_&_&_&_&E)];[|vm_compute in E;discriminate E].
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L.
rewrite installed_union_order in At,L.
destruct(YkiF(fun z=>seeded owns bs ts arr others Src bw ow z/\Yl z ow 24=panSem.Word m)initial(Yl9o initial owns bs ts arr others Src bw ow m M)Yuo YT1 x merge_stage u(fun _ I=>I)At(conj(ex_intro _ hp(ex_intro _ old(conj T S)))Count)eq_refl L)as[(off&I&E&_)|(y&Ry& (Sy&Cy) &Ly)];[unfold Yy3 in E;rewrite merge_stage_shape in E;discriminate E|].
destruct(tail_entry y merge_stage u eq_refl(or_introl eq_refl)Ly)as(o&b&Eo&_&Eb&Re&Which).
destruct(Yks5 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(-> & -> &_).
assert(Eu:u=set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y)).
{ destruct Which as[(_&E)|(v2&_&Lw)];[exact E|exfalso].
pose proof(YkiM _ _ _ _ Lw ltac:(vm_compute;reflexivity))as X;rewrite(proj1(proj2 stage_rest_clean))in X;discriminate X. }
destruct Sy as(h&old2&Ty&_&Co&_).
destruct(Yf3P y h owns bs ts arr old2 others ow Ty Co)as(q&Iq&Aq&Rq).
destruct(Ykhy y h q Rq)as(n&Cell&Le);rewrite Aq in Cell.
rewrite Cy in Cell;injection Cell as<-;exists m;split;[|apply N.le_refl].
subst u;pose proof(Yf3O y h q Rq)as _.
destruct(Qb9i.load_word _ _ v Ev)as(n2& ->).
assert(Yl y ow 24=panSem.Word n2).
{ refine(YlY(set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y))_(ow+n2w 24)%w n2 _ Ev).
refine(Ybj _ _ ow(n2w 24)_);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
congruence.
Qed.
End QdX2.
Module QdX3.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QZ QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM Qcnz QdLF QdPQ QdPP QdPU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdX1 QdX0 QdTj QdTk QdPV QZ QeN.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yae sys Ybf z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yl z tx 32=panSem.Word tab/\Yl s tx 32=panSem.Word tab/\ Yl s tab 24=Yl z tab 24.
Theorem Yl9q input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(s:S),reached QG.entry_call start Yae sys ->reached Yae sys merge_program s ->lower+1<=clock s ->exists bs tx arr extra H Old,YXU s bs tx arr extra H Old/\outer_receipt sys s tx.
Proof.
intros D start U P Scans sys s Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YksD sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&final&Route&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yas _ _ _ _ Build)as T3.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
pose proof(Yas _ _ _ _ Route)as T4.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(Yl9n out input ctxt s0 k sys inc b final s bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Run ltac:(lia)Site Fe Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&Link&extra&H&Old&Seed);[|exact Before|].
2:{ exists bs,tx,arr,extra,H,Old;split;[exact Seed|].
destruct Link as(z&outerTab&Rz&Info);exists z,outerTab;split;[|exact Info].
exact(reached_trans _ _ _ _ _ _ Route(reached_trans _ _ _ _ _ _ Build Rz)). }
intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
  Theorem Yl9r:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys merge_program s ->exists bs tx arr extra H Old,YXU s bs tx arr extra H Old/\outer_receipt(Ycw 1 sys)s tx).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
destruct(Yl9q input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 s) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed&Link).
exists bs,tx,arr,extra,H,Old;split;[exact(YksM 1 s _ _ _ _ _ _ Seed)|exact Link].
Qed.
End Facts.
End QdX3.
Module QdX4.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ Qae QJ Qaf QQ QY QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QU QJ Qef.
Import alignment.
Import Q2U QaJ.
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
Import QN QT QU QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QaZ QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ QbE QEH QO7 Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qe0 Qc69 Qb9j Qb9g Qb9h Qwm QpZ Qok QatH QWI QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Import SiteTracker QY Qaq QdLJ QdLK QbT.
Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock s)) ->code s=Yi ->Yh7 s hp owns bs ts arr old others ->List.In off YT1 ->YJ(Yy3 off)(strlit "htab_union_into")args ->QJ.entry_call s(strlit "htab_union_into")args union_code ls rt ->QbT.Ybq(set_locals ls(dec_clock s))union_code(union_allowance inner_limit).
Proof.
intros M Root C T Off(_& <-)En.
destruct(YkiG off Off)as(bspec&tspec&Ib&Ob&It&Ot&Wd&_).
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
destruct(Ybv s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YZf s _ bs off(Yo dst)Bs(conj Dd Sd)),(YZf s _ ts off(Yo src)Ts(conj Ds Ss))in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Fen:Yj en=Yj s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yo dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yo src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yj en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yaw src=Yaw dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
destruct(Ykhz s hp owns bs ts arr _ others src T Isrc)as(n&Cell&Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Ya en(strlit "src")(Yo src) ->Ya en(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp owns bs ts arr old(o1++dst::o2) ->Yl en(Yo src)24=panSem.Word n ->w2n n<=inner_limit ->QbT.Ybq en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YkiE q=true ->lreach merge_program x q c -> (exists off,List.In off YT1/\q=Yy3 off/\ forall args ls rt,YJ q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->QbT.Ybq(set_locals ls(dec_clock c))union_code(union_allowance inner_limit)) \/exists y,reached merge_program x Yuo y/\YkiI owns bs ts arr others y/\lreach Yuo y q c.
Proof.
intros M At T N L.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkiF(YkiI owns bs ts arr others)initial(YkiJ initial owns bs ts arr others M)Yuo YT1 x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QdX4.
Module QdX5.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal Qay QbM.
Import Qax1 Qa9 Qat QaJ Qbh QT QU QQ QN Qha Qab QaT QJ Qau Qax2 QKz Qef Qax5.
Import SiteTracker.
Import Qawz QiN QaQ.
Import Qpa.
Import QG QbX QaM QbT Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import Qab QaM QaX QaQ Qat QaCs.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
Import QbY QdJG QdJI Qhj FrameIterationWork QG.
Import QU QQ ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qax1 Qa9 Qat QaJ Qbh QT QU QQ QN Qha Qab QaT QJ Qau.
Import Qax2 QKz Qef Qax5.
Import SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QaQ.
Import Qpa.
Import QG QbX QaM.
Import QbT.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qat QJ QQ QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qau QaT Qat QU QJ Qef.
Import alignment.
Import QaJ.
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
Import QN QT QU QQ QaQ QiF Qef QJ Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP.
Import Qau Qkb QNJ Qa9 Qat QaT QaX QJ.
Import Qsd Qe0 Qb9g Qb9h Qb9f Qax5 QWI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdLJ QdX4.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf3N owns bs ts arr o b key src(Yj u2) ->evaluate(miss_arm,u2)=(None,w2) ->forall locals2 dw,mapped initial ->reached QG.entry_call initial union_code(set_locals locals2(dec_clock w2)) ->FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->FLOOKUP locals2(strlit "src")=Some(ValWord src) ->QbT.Ybq(set_locals locals2(dec_clock w2))union_code(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YRh,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf3Q x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf3g x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcE x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YD in Cw;lia. }
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybl x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf3f w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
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
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YH6 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhr w1(Yo rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(Y50 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ys0 x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiB w1(Yo qt)key)by(apply(YeGj x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YEv w1 rb)by exact(Y0i x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf3e w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
set(old':=pre++Yd7 rb new::post).
assert(ReadyD:YaB fs stop dst).
{ apply(Ys0 w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Ykhz fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n&Cell&Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdX5.
Module QdX6.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal Qay QbM.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT Qaq QJ Qef Qax5 Q56.
Import SiteTracker.
Import Qax9 Qax8 QiN QZ QaQ.
Import QbC.
Import QG QFU QbX Qvg QaM QbT QaN QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import QFU QZ Qab QaM QaX QaQ Qat Qaq QaCs.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
Import QbY QdJG QdJI Qhj FrameIterationWork QG.
Import QU QaN QQ ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT Qaq QJ.
Import Qef Qax5 Q56.
Import Qvg SiteTracker.
Import Permutation.
Import Qax9 Qax8.
Import lemmas.
Import QiN QZ QaQ.
Import QbC.
Import QG QFU QbX Qvg QaM.
Import QbT QaN.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QZ QJ QQ QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qdb QaT Qat QU QJ Qef.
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
Import QN QT QU QQ Qdb QaN QaQ QiF Qef QJ Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP QZ.
Import Qvg Qkb QNJ Qa9 Qat QaT QaX QJ.
Import Qe0 Qax9 Qax8 Qb9g Qb9h Qb9f Qax5 Qoj QWI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9c QZ QFU Qvg QbX Q56 QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdLJ QdX4 QbC QdX5 QdPP.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YKV owns bs ts arr o b(Yj s) ->lreach YS6 s site c ->YJ site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->QbT.Ybq(set_locals ls(dec_clock c))union_code(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YS6 in At.
destruct(Qe0.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeH0 s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeH2 _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yj u0=Yj en)by exact(YCM(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9e.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf3Q x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf3P x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf3O x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Yf36 en ow Src)by exact(Yf38 x0 en ow Src Dm Mm Iv).
destruct(Yf3J en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeGy eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf3N owns bs ts arr o b key src(Yj u)).
{ destruct(Yf3Q en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf3R en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YHK in Reach.
destruct(Qe0.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf3T u _ _ _(proj1 Mu)A)as(-> &bw' &key' &Lbw&Ek&Lt2&Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yj g0=Yj eg)by exact(Ysl eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YIa m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold Y7H in Rest.
destruct(Qe0.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YI _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yj z2=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y3i by congruence;rewrite Y3i by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y3i by discriminate;rewrite Yf3X;reflexivity. }
clearbody z2.
destruct(Qe0.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(Yks2 _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(Qe0.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YI _ _ _ _ Br M2)as Mw.
destruct(Yf3U w2 _ _ _(proj1 Mw)Into)as(_&dw&sw&Ldw&Es&Ld&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybg(strlit "s")(If YKP miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.
intros Mi Ren.
change(evaluate(If YKP miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YKP=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YKP;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(Yc5 _ _ _ _ Br)as(zv&EvalZ& ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as<-.
assert(Edw:dw=val)by(rewrite Yf3X in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>Yo q1)in Ov.
destruct(YZM x0 h owns bs ts arr old others bw Tx Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Values:YmE x0 bw P).
{ pose proof(Yf3K x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:YmE eg bw P)by(apply(Yf3V x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YHP eg g0 _ Run2)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YJ0 eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q&Iq&Aq2&Bq&Rq2) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(Ykhz x0 h owns bs ts arr old others qs Tx Iqs)as(n&Cell&Le).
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
+change(Yl(Yj en2) (Yo qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdX6.
Module QdX7.
Import QaX QaCs.
Import Qem QeN Qso Qwq QsZ QMv QPV QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal QbM.
Import Qa9 Qat QT QQ QN Qha Qab QaT QJ Qaf QY Qef Qax5.
Import SiteTracker.
Import QiN QaQ.
Import Qac.
Import QG QbX QaM Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import Qaf Qab QaM QaX QaQ Qat QaCs Qac.
Import QN QT QJ Qem QeN Qso Qwq QsZ QMv QPV QdJH Qfl.
Import QbY QdJG QdJI Qhj QY FrameIterationWork QG.
Import QQ ProtectedGlobal QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QQ QN Qha Qab QaT QJ Qaf QY.
Import Qef Qax5.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import Qac.
Import QG QbX QaM.
  Import Qaso Qj2.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QJ Qaf QQ Qac QY QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 QaT Qat QJ Qef.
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
Import QN QT QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP.
Import QaZ Qkb Qa9 Qat QaT QaX QJ.
Import Qe0 QdLE Qb9d Qc68 Qb9j Qb9g Qb9h Qb9f Qwm QpZ Qax5 QWI QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9i QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdLJ QdX4 QdX6 QdPP.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow ->YbZ merge_program x union_code(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Yki9 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkiD x u L)|].
assert(Ns:YkiE site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En Root)|].
destruct(Yks6 initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(Yy3 off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(Yki1 _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Yks5 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb9i.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(reached_trans _ _ _ _ _ _ Ry(reached_trans _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YN _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 Yks7)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YKV owns bs ts arr o b(Yj st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Ys6 _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhVA merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf3a initial owns bs ts arr _ _ M(Qb9h.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)) (dec_clock a)z r(reached_trans _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf3E e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf3E e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(Ykhw _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(reached_trans _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
*rewrite(Yf3E e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf3E e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End QdX7.
Module QdX8.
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
Import QU Qab QaM QaX QaQ Qat QaCs ProtectedGlobal Qao Qay.
Import QN QT QQ QJ Qem QeN Qfl.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN QdJ6 QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork.
Import QU QQ QdIz ProtectedGlobal Qao Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QbX QaM.
Import QbT QnS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkRo++YkRm)).
Import QkT Qaso QRM Qj2.
Open Scope N_scope.
Import QdLF.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:YbZ merge_program s YxV n ->@Yhi F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YxV).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YxV,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;exact Sites.
- exact(Ydr _ _ _ _(YFD _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Lemma price_round:YbZ merge_program s YxV n ->YbZ merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YP2 merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:YbZ merge_program s YxV n ->outer_entries s M ->YbZ merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:QbT.Ybq u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in*.
assert(Exact:QbT.Ybq u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YA(While merge_guard merge_round)+(YA(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTS;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTS;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGO _ finish _ 2 x Mx);[|exact(@YdY F _ YFD finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye63 c)Le)].
refine(@Ye64 F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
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
assert(S3:YA(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->YbZ merge_program s YxV n ->outer_entries s M ->QbT.Ybq s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YS4;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(price_stage M Sites Outer). }
pose proof(YP2 merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in*;lia.
Qed.
End Budget.
End QdX8.
Module QdX9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QMv QPV.
Open Scope N_scope.
Import Qay Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QZ QaM QbF Qac QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QMv QUM QdLF QdPP QdPU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdX1 QdX0 QdTj QdTk QdPV Qcz QZ QeN.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yae sys Ybf z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yl z tx 32=panSem.Word tab/\Yl s tx 32=panSem.Word tab/\ Yl s tab 24=Yl z tab 24.
Import QdX2 QdX3 QWI Qac.
Import words.
Import QdX7 QdLJ QdX8.
Definition merge_base:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Definition merge_byte:N:=875000000000.
Lemma merge_affine m d:120*m<=d ->priced_merge(union_allowance inner_limit)m<=merge_base+merge_byte*d.
Proof.
intros D.
assert(Unit:merge_step+union_allowance inner_limit<=merge_byte*120)by(vm_compute;discriminate).
change merge_base with(priced_merge(union_allowance inner_limit)0);unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite<-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_merge_delta:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys merge_program s ->forall d,(forall z,reached Yae(Ycw 1 sys)Ybf z ->room sys<=room z+d) ->QbT.Ybq s merge_program(merge_base+merge_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Yl9r Ycn Yei) (Yi9 1 _(transaction_delta Ycn Yei))))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &z&tab&Rz&Tz&Oz&Os&Same).
destruct(Delta(Ycw 1 sys)z(Yg3 1 _ _ _ _ Root)Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &Budget).
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+120*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof((merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(Yl9p _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply merge_affine;lia.
Qed.
End Facts.
End QdX9.
Module QdXA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qak QeN Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import QdWy QrC.
Lemma Yl9s {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok Yae=true -> (forall d,(forall z,reached Yae(Ycw 1 s)Ybf z ->room s<=room z+d) ->YdR rate s Yae(price+byte*d)) ->YdR(rate+byte)s Yae price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YdS _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yae(Ycw 1 s)Ybf z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(Yl9i(Ycw 1 s)z(Ycw 1 t)r M R(YHf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QdXA.
Module QdXB.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import Qrl QcJq QdJY QdOs.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition list_specs:specs:=[(strlit "access_list_payload_len",Ye4 5331109037302060416746);(strlit "auth_list_payload_len",Ye4 34753665834868795242671);(strlit "auth_payload_len",Ye4 2000); (strlit "tx_put_u256",Ye4 13100);(strlit "rlp_encode_word",Ye4 390);(strlit "rlp_list_header_len",Ye4 200);(strlit "rlp_encode_list_header",Ye4 390); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Ys2(w2n n)|_=>0 end) (fun vs v=>YOm vs v/\YkpI vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct YkpL as(D1&D2&D3&D4&D5&D6&D7).
unfold list_specs.
apply specs_cons;[refine(row_spec F _ _ _ _ _ D1 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D2 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(Yt8 F _ _ _ _ _ D4(YkpM F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YkpK F)|apply specs_nil].
Qed.
Definition grants_price:N:=34753666000000000000000.
Theorem grants_work F:@Yb1 F YA(Yh guestFn_tx_put_authorizations)grants_price.
Proof.
refine(Yhy1 list_specs 30 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye2(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i/\a<=34753665834868795252671+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkpH(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold YgD in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w|- _=>exact(YkpQ _ 120 i _ eq_refl eq_refl Ch(YkpS _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition access_price:N:=11000000000000000000000.
Theorem access_work F:@Yb1 F YA(Yh guestFn_tx_put_access_list)access_price.
Proof.
refine(Yhy1 list_specs 60 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye2(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=5331109037302060426746+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkpH(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold YgD in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with|- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;apply(Ye2(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4); (strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j/\e<=t0+2000*j)); [exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];intros l u' e(j&p' &q' & -> &Ch' &Co');pose proof(YkpH keys 32 j eq_refl Ch')as Top';unfold YgD in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_/\YkpI[_;_;panSem.Val(Word(n2w 32))]_|- _=>destruct S as[_ S];unfold YkpI in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(YkpQ _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _|- _=>refine(YkpR _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w|- _=>exact(YkpQ _ 24 i _ eq_refl eq_refl Ch(YkpS _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdXB.
Module QdXC.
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
Import QN QT QaQ QJ QaT Qlc QbY QaF1 QiF Qab.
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
Import Qem QeN Qbe Qap Qa7 Qum Qab QbM QaP Qf0 QN QT.
Import FrameIterationWork QJ Qbq.
Import Qds QeC Qhc Qfo QmY QjS Qfl Quq QdKK QdJK QdJj QdJY QdOs QdOw Qe4 Qcg QdXB QdOx QFv.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step(l:list(mlstring*N))f:=match FLOOKUP Yi f with None=>l|Some(_,(p,_))=>match Ym4(Yjj l)2 p with Some n=>(f,n)::l|None=>l end end.
Definition signing_plan:=List.map strlit["tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::Ysn.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yi Ykqc Ym4 Yjj.
Lemma signing_step_ok l f:List.Forall(YaW root start)l ->List.Forall(YaW root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(Ym4 _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in*;rewrite D in D0;injection D0 as<- <- <-.
exact(YWd root start _ 2(YBK _ _ l G)p n Q).
Qed.
Theorem signed_list_ok:List.Forall(YaW root start)Ysn ->List.Forall(YaW root start)signed_list.
Proof.
intros G;rewrite<-signed_list_checked.
apply(Yp4 signing_step(List.Forall(YaW root start))signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|exact G]].
- intros ps p sh D;vm_compute in D;injection D as _<- _;exact(Ydr root start _ _(access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _<- _;exact(Ydr root start _ _(grants_work F)).
Qed.
End Over.
Eval vm_compute in List.map snd(List.firstn 15 signed_list).
End QdXC.
Module QdXD.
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
Import QN QT QG QJ Qay.
Import QdPX QdPa QdW1 QdOv QFv Qjq Qfl Qcl Qcn QcR Qej QdOu QdOx QdPO QbM Qhf Qcg.
Import QdW2 QdW3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdW4 QLf.
Theorem deletions_paid:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>Ybt tx_rate QG.entry_call(set_clock k s0)QdOv.YMZ del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YkqE(set_clock k s0)YksU))by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Ykry A B)Dels))).
intros input ctxt s0 k(Facts& (L&_) &Count);unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(YBK QG.entry_call(set_clock k s0)Ysn L)as E.
rewrite<-del_paid_is;refine(Yl89 _ M tx_rate item_price Yl8B YksU _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl83 rt item_price D Yl8A).
- exact(YUx QG.entry_call _[]_ E(List.Forall_nil _)_ _ Yl8C).
Qed.
End QdXD.
Module QdXE.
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
Import QN QT QJ Qaf QQ Qak Qac Qab Qax Qb12 QaQ Qad Qae Qmv Qb1Z Qeu QU QaM.
Open Scope N_scope.
Import QB3 Qf0 Qji Qlc Qex Qbj QaB Qlg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ.
Open Scope N_scope.
Import QaM Qac QbFK.
Import ProtectedGlobal QbB Qad Qax QB3 Qex QU Qji Qab QQ Qaf.
Import Ast.
Import QN QT Qak Qa4 Qgh Qaex Qbj QaB Qae QJ.
Import SourceSemantics Parameters.
Import alignment.
Import QbFK Q9z Qcz Qcg.
Local Opaque evaluate Yi.
  Lemma Yl9t {F}(gate last:state 64 F)ret hp:mapped gate ->Yn gate hp ->w2n hp<=w2n Yy ->evaluate(YfWd,gate)=(Some(panSem.Return ret),last) ->ret=ValWord hp/\Yn last(Yac hp(n2w 24)) /\ w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy.
Proof.
intros Mg H High Out;unfold Yn in H.
destruct(Ybd _ _ _ _ _ _ _ _ Out)as(vs&alloc&ls&rt&val&z&fin&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(dst&Ptr&Grow&Cap& -> &Mem&G)end.
change(Yn gate dst)in Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Grow High);change(w2n(n2w 24:word 64))with 24 in Grow.
match type of Tail with evaluate(_,?entry)=_=>set(u:=entry)in*end.
destruct(YaG YfWb YfWc u fin ret eq_refl Tail)as(mid&Copy&Ret).
assert(Mu:mapped u)by(exact(YI _ _ _ _ Alloc Mg)).
destruct(Ydh u mid None _ _ Copy)as(p&ls&rt&rv&v& (xs&Args&Look&_) &Body&Frame&Loc).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(YOW(set_locals ls(dec_clock u))v _(proj1 Mu)Body)as Globals.
assert(Dst:Ya mid(strlit "addr")hp).
{ unfold Ya;rewrite Loc;unfold u;cbn[YFM set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YOg _ _ _ _ Ret)as ->.
unfold YfWc in Ret;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite Dst in Ret;destruct(_<=?_)in Ret;[injection Ret as<-|discriminate Ret].
split;[reflexivity|split].
- unfold Yn;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 24))));rewrite(f_equal(@globals _ _)Frame:globals mid=globals v),Globals.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 24))));rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity].
- exact(conj Grow Cap).
Qed.
Theorem Yl9u {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Ylz,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->ret=ValWord hp/\Yn t(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy.
Proof.
intros M H Cap E NZ.
destruct(YfWY _ _ _ _ recovery_capture_path Ylz s s t ret(reached_root _ _)E NZ)as(gate&last&Path&Visit&_&Run).
pose proof(YbDU _ _(YbM _ 4)_ _ _ _ _ Path(proj1 M)authority_capture_globals)as Heap.
assert(Hg:Yn gate hp)by(unfold Yn;rewrite Heap;exact H).
destruct(Ykq _ _ _ _ _ Path _ _ Run)as(end1&E1&Frame1);rewrite E in E1;injection E1 as<-.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Mark&R&Tail& ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock gate))z(Var Global(strlit "heap_ptr"))hp val Hg Mark)as(-> & ->).
match type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Slot:Ya entry(strlit "mark")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfWY _ _ _ _ recovery_release_path Ylz s entry fin ret R Tail NZ)as(release&end2&Path2&At2&Keep&Run2).
assert(Slot2:Ya release(strlit "mark")hp)by(unfold Ya;rewrite(Keep _(or_introl eq_refl));exact Slot).
destruct(Ykq _ _ _ _ _ Path2 _ _ Run2)as(end3&E3&Frame2);rewrite Tail in E3;injection E3 as<-.
destruct(YaG YfWi YfWd release end2 ret eq_refl Run2)as(alloc&Release&Out).
destruct(YdNe release alloc hp(YN _ _(proj1 M)_ _ At2)Slot2 Release)as(Ptr&_).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Release))as Site.
destruct(Yl9t alloc end2 ret hp(path_mapped _ _ _ _ M Site)Ptr Cap Out)as(Val&Top&Size).
split;[exact Val|split;[|exact Size]].
unfold Yn;rewrite(f_equal(@globals _ _)Frame1:globals t=globals fin),(f_equal(@globals _ _)Frame2:globals fin=globals end2);exact Top.
Qed.
Theorem Yl9v {F}(s t:state 64 F)ret:mapped s ->has_heap s ->evaluate(Ylz,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->room t+24<=room s.
Proof.
intros M(low&hp&H&_&Cap)E NZ.
destruct(Yl9u s t hp ret M H Cap E NZ)as(_&Top&Lo&Hi).
rewrite(Ytr s hp H Cap),(Ytr t _ Top Hi);lia.
Qed.
End QdXE.
Module QdXF.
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
Import QU QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qdo QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Open Scope N_scope.
Import Qdo Q9z QdXE Qcz Qcg.
Local Opaque evaluate Yi.
  Example recovery_floor:floor_ok Ylz=true.
Proof. vm_compute;reflexivity. Qed.
Example recovery_entry:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Ylz,One)).
Proof. vm_compute;reflexivity. Qed.
Section Split.
Context {F:Type}.
Variables C hi:N.
Variable slot:mlstring.
Variable root:prog 64.
Variable start:state 64 F.
Definition Yl9w p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Ya s slot(n2w 0) ->YdR C s p b.
Definition banked(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+owed C r t<=b+C*room s/\(resumes r=true ->has_heap t) /\(r=None ->Ya t slot(n2w 0) \/k+hi+C*room t<=b+C*room s).
Definition bank p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Ya s slot(n2w 0) ->banked s p b.
Lemma Yl9x(s:state 64 F)key v:key<>slot ->Ya s slot(n2w 0) ->Ya(set_var key v s)slot(n2w 0).
Proof. intros Ne Z;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[contradiction(Ne Bad)|exact Z]. Qed.
Lemma kept_zero(u:state 64 F):Ya u slot(n2w 0+n2w 0)%w ->Ya u slot(n2w 0).
Proof. rewrite(proj1 WORD_ADD_0);auto. Qed.
Lemma Yl9y(x:state 64 F)key o:key<>slot ->Ya x slot(n2w 0) ->Ya(set_locals(res_var(locals x)(key,o))x)slot(n2w 0).
Proof. intros Ne Z;unfold Ya;cbn[set_locals locals];destruct o;cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _)as[Bad|_];try exact Z;contradiction(Ne Bad). Qed.
Lemma Yl9z:bank panLang.Skip 1.
Proof.
intros s Re M H Z r t k E Nt W;rewrite evaluate_eqn in E;injection E as<- <-;rewrite YaO in W;injection W as<-.
split;[cbn[owed resumes];change(YA panLang.Skip)with 1;lia|split;[intros _;exact H|intros _;left;exact Z]].
Qed.
Lemma zero_bound(s:state 64 F)v:eval s(panLang.Const(n2w 0))=Some v ->Ya(set_var slot v s)slot(n2w 0).
Proof. intro V;injection V as<-;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]. Qed.
Lemma YlA0 p a:Ybt C root start p a ->Yl9w p a.
Proof. intros P s Re M H _;exact(P s Re M H). Qed.
Lemma zero_guard p a:let g:=Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0))in Yl9w(If g p panLang.Skip)(YA(If g p panLang.Skip)+(1+a)).
Proof.
intros g s Re M H Z r t k E Nt W.
assert(G:eval s g=Some(ValWord(n2w 0)))by(unfold g;cbn[eval];rewrite Z;vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;rewrite<-?YaO in W.
change((if negb(bool_decide((n2w 0:word 64)=n2w 0))then evaluate(p,s)else evaluate(panLang.Skip,s))=(r,t))in E.
change(Yix(YA(If g p panLang.Skip))(if negb(bool_decide((n2w 0:word 64)=n2w 0))then source_work YA p s else Some 1)=Some k)in W.
assert(Nb:bool_decide((n2w 0:word 64)=n2w 0)=true)by(vm_compute;reflexivity);rewrite Nb in E,W.
cbn[negb]in E,W;rewrite evaluate_eqn in E;injection E as<- <-.
change(Some(YA(If g p panLang.Skip)+1)=Some k)in W.
assert(Hk:k=YA(If g p panLang.Skip)+1)by(clear -W;congruence);subst k.
split;[cbn[owed resumes];lia|intros _;exact H].
Qed.
Lemma zero_dec key sh e q n:key<>slot ->Yl9w q n ->Yl9w(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Ne Q s Re M H Zs r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H(Yl9x s key v Ne Zs)o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma zero_open sh e q n:e=panLang.Const(n2w 0) ->Yl9w q n ->Ybt C root start(Dec slot sh e q) (YA(Dec slot sh e q)+n).
Proof.
intros He Q s Re M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (slot,v))s)with(set_var slot v s)in*.
destruct(evaluate(q,set_var slot v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var slot v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var slot v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H(zero_bound s v(eq_trans(f_equal(eval s)(eq_sym He))V))o z j B Nt J)as(P&G).
change(room(set_var slot v s))with(room s)in P.
split;[change(YA(Dec slot sh e q)+j+owed C o z<=YA(Dec slot sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma zero_bind key sh f args q a b:key<>slot -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ybt C root start body a) ->Yl9w q b ->Yl9w(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros Ne P Q s Re M H Zs r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Ybt C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl) (Yl9x(set_locals(locals s)z)key v Ne Zs)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma zero_seq p q a b:nested_stride slot p=Some 0 ->Yl9w p a ->Yl9w q b ->Yl9w(Seq p q) (1+(a+b)).
Proof.
intros Same P Q s Re M H Zs r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H Zs)as Ps.
pose proof(YhI slot p 0 Same s _ Zs)as Kept;destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl) (kept_zero _ Kept)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YlA1 e p q a b:bank p a ->bank q b ->bank(If e p q) (YA(If e p q)+N.max a b).
Proof.
intros P Q s Re M H Zs r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
rewrite<-?YaO in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H Zs _ _ _ E Nt J)as(X&Y&Z1);split;[lia|split;[exact Y|intro N0;destruct(Z1 N0)as[Z2|Z2];[left;exact Z2|right;lia]]].
- destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H Zs _ _ _ E Nt J)as(X&Y&Z1);split;[lia|split;[exact Y|intro N0;destruct(Z1 N0)as[Z2|Z2];[left;exact Z2|right;lia]]].
Qed.
Lemma bank_seq p q a b:bank p a ->Yl9w q b ->Ybt C root start q hi ->Yl9w(Seq p q) (1+(a+b)).
Proof.
intros P Q Dear s Re M H Zs r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H Zs)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y&_);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y& [Z|Rich]);[exact eq_refl|..];cbn[owed resumes]in X.
+destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)Z _ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
+destruct(Dear u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma bank_recover key args rest a y:let f:=strlit "recover_authority" in let test:=Cmp NotEqual(Var Local key)(panLang.Const(n2w 0))in let q:=If test rest panLang.Skip in key<>slot ->YbZ root start Ylz a ->Ybt C root start rest y ->y+hi<=C*24 ->bank(DecCall key One f args q) (YA(DecCall key One f args q)+(a+(YA q+1))).
Proof.
intros f test q Ne P Q Cap s Re M H Zs r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(body=Ylz)as ->.
{ unfold lookup_code in L;rewrite(proj1 M)in L;change(FLOOKUP Yi f)with(FLOOKUP Yi(strlit "recover_authority"))in L;rewrite recovery_entry in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(entry:=set_locals ls(dec_clock s))in*.
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key One f args q s Ylz ls rt En))as Rb.
pose proof(Yri C root start Ylz a recovery_floor P entry Rb M H)as Bd.
destruct(evaluate(Ylz,entry))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA Ylz entry)as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);pose proof(P entry o z j Rb M B Good J)as Flat;change(room entry)with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|split;[try discriminate;intros _;exact(Y eq_refl)|discriminate]]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
match type of W with context[source_work _ q ?e0] =>set(next:=e0)in*end.
assert(Zn:Ya next slot(n2w 0))by exact(Yl9x(set_locals(locals s)z)key v Ne Zs).
assert(Kn:FLOOKUP(locals next)key=Some v)by(unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]).
destruct v as[[w]|fs|nm fs];cbn[shape_of]in S1;try discriminate S1.
assert(Reach:reached root start q next)by exact(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)).
destruct(Yaz YA q next)as[h Hw];rewrite Hw in W.
destruct(evaluate(q,next))as[o2 y0]eqn:Qe;injection E as<- <-;injection W as<-.
pose proof(evaluate_eqn q next)as Q1;rewrite Qe in Q1;unfold q in Q1;cbn[evaluate_body]in Q1.
assert(T0:eval next test=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1))).
{ unfold test;cbn[eval];rewrite Kn;cbn;destruct(bool_decide(w=n2w 0))eqn:Bw;[apply bool_decide_spec in Bw;subst w|];cbn;rewrite ?Bw;reflexivity. }
rewrite T0 in Q1.
unfold q in Hw;rewrite YaO in Hw;cbn[work_layer]in Hw;rewrite T0 in Hw;rewrite<-?YaO in Hw.
destruct(bool_decide(w=n2w 0))eqn:Bw.
- cbn in Q1,Hw;rewrite evaluate_eqn in Q1;cbn[evaluate_body]in Q1;injection Q1 as -> ->.
injection Hw as<-.
split;[lazymatch goal with|-_+owed C _ ?w<=_=>change(owed C None w)with(C*room z)end;change(YA q)with 4;lia|split;[intros _;exact(Y eq_refl)|intros _;left]].
exact(Yl9y next key _ Ne Zn).
- assert(N1:bool_decide((n2w 1:word 64)=n2w 0)=false)by(vm_compute;reflexivity).
cbv beta iota in Q1,Hw,T0;try match type of Q1 with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Q1;cbn[negb]in Q1 end;try match type of Hw with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Hw;cbn[negb]in Hw end.
assert(Edge:reached root start rest next).
{ pose proof(branch_run test rest panLang.Skip next(n2w 1)T0)as Br;match type of Br with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Br;cbn[negb]in Br end;exact(reached_child _ _ _ _ _ _ Reach Br). }
destruct(Yaz YA rest next)as[j2 J2];rewrite J2 in Hw;assert(Hh:h=4+j2)by(change(Some(4+j2)=Some h)in Hw;clear -Hw;congruence);clear Hw;subst h.
destruct(Q next Edge Mz(Y eq_refl)o2 y0 j2(eq_sym Q1)good J2)as(X2&Y2).
assert(W0:ValWord w<>ValWord(n2w 0))by(intro Bad;injection Bad as Bad;pose proof(proj2(bool_decide_spec(w=n2w 0))Bad)as Bt;congruence).
pose proof(Yl9v entry z(ValWord w)M H B W0)as Took;change(room entry)with(room s)in Took.
assert(Mul:C*room z+C*24<=C*room s)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Took).
change(room next)with(room z)in X2.
split;[lazymatch goal with|-_+owed C _ ?w0<=_=>change(owed C o2 w0)with(owed C o2 y0)end;try(change(YA q)with 4);lia|split;[exact Y2|intros ->;right]].
cbn[owed resumes]in X2;lazymatch goal with|-_+C*room ?w0<=_=>change(room w0)with(room y0)end;try(change(YA q)with 4);lia.
Qed.
End Split.
End QdXF.
Module QdXG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbA Qdo.
Import SourceSemantics.
Import Qfj.
Import Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import Qao Qay Qbx QbA FrameIterationWork QJ QbM.
Import Qa5i QdKn QaM QkT Qfj Qdo Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qxm Qjq Qcg Qvu.
Open Scope N_scope.
Import Qdo QDY QdXF.
Local Opaque evaluate source_work.
  Local Abbreviation slot:=(strlit "authority").
Definition under(p:prog 64):prog 64:=match p with Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>b|_=>panLang.Skip end.
Definition first_part(p:prog 64):prog 64:=match p with Seq a _=>a|_=>panLang.Skip end.
Definition taken(p:prog 64):prog 64:=match p with If _ a _=>a|_=>panLang.Skip end.
Definition opened:=under YAf.
Definition checks:=under(under(under(under(under opened)))).
Definition check_one:=first_part checks.
Definition YlA2:=first_part(under checks).
Definition recovering:=first_part(under(under checks)).
Definition closing:=under(under(under checks)).
Definition commits:=taken(first_part closing).
Definition advance:=under closing.
Definition recovered:=taken(under(taken(taken recovering))).
Definition YlA3(p:prog 64):exp 64:=match p with Dec _ _ e _|If e _ _=>e|_=>panLang.Const(n2w 0)end.
Definition bound_shape(p:prog 64):shape:=match p with Dec _ sh _ _=>sh|_=>One end.
Definition YlA4(p:prog 64):list(exp 64):=match p with DecCall _ _ _ l _=>l|_=>[]end.
Definition ea:=YlA3 YAf.
Definition eb:=bound_shape(under opened).
Definition ec:=YlA3(under opened).
Definition ed:=YlA4(under(under opened)).
Definition ee:=YlA4(under(under(under opened))).
Definition ei:=YlA3(under(under(under(under opened)))).
Definition eg:=YlA3 recovering.
Definition eh:=YlA3(taken recovering).
Definition ej:=YlA4(taken(taken recovering)).
Example YblT:let q:=Dec(strlit "cid_ok")One ei checks in YAf=Dec(strlit "auth")One ea opened/\opened=Dec slot One(panLang.Const(n2w 0))(Dec(strlit "cid")eb ec(DecCall(strlit "cz")One(strlit "u256_is_zero")ed(DecCall(strlit "cfit")One(strlit "u256_fits_word")ee q))) /\ checks=Seq check_one(Seq YlA2(Seq recovering closing)) /\ recovering=If eg(If eh(DecCall(strlit "rec")One(strlit "recover_authority")ej(If(Cmp NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)))recovered panLang.Skip))panLang.Skip)panLang.Skip/\ closing=Seq(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)advance.
Proof. repeat split. Qed.
Example item_strides:nested_stride slot check_one=Some 0/\nested_stride slot YlA2=Some 0/\nested_stride slot(first_part closing)=Some 0.
Proof. repeat split;vm_compute;reflexivity. Qed.
Definition YlA5 C m p:option N:=paid_quote C(Yrk m) (YaI m) (YkgH C m)no_mark 60 p.
Definition cheap_item C m:option N:=match YaI m(strlit "u256_is_zero"),YaI m(strlit "u256_fits_word"),YaI m(strlit "recover_authority")with Some z,Some w,Some v=>match YlA5 C m check_one,YlA5 C m YlA2,YlA5 C m recovered,YlA5 C m closing,YlA5 C m advance with Some a,Some b,Some y,Some hi,Some s=>if y+hi<=?C*24 then Some(60+z+w+v+a+b+s)else None|_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>paid_quote C(Yrk m) (YaI m) (YkgH C m) (loop_mark(YA YMS+(YA YMS+n)*Yko 120))60 YZK end.
Local Opaque YoX sharp_rows Yea Yi paid_quote.
Example flat_floors:floor_ok(Yh guestFn_u256_is_zero)=true/\floor_ok(Yh guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_is_zero"))=Some(Yh guestFn_u256_is_zero) /\ option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_fits_word"))=Some(Yh guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:YoP.
Hypothesis Env:Yhi root start(YaI m).
Lemma part_ok p n:YlA5 C m p=Some n ->Ybt C root start p n.
Proof.
intro Q;unfold YlA5 in Q.
assert(N0:forall q j,List.In(q,j) (marked_regions no_mark p) ->Ybt C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(Yrk m) (YaI m) (YkgH C m)no_mark root start(YTh root start m Env)Env(YkgM root start C m Env)60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some body ->floor_ok body=true ->YaI m f=Some n ->forall ps b rt,FLOOKUP Yi f=Some(ps,(b,rt)) ->Ybt C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(Yri C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Lemma cheap_item_ok n:cheap_item C m=Some n ->Ybt C root start YAf n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q]end.
destruct(_<=?_)eqn:Cap in Q;[|discriminate Q];apply N.leb_le in Cap.
destruct YblT as(S1&S2&S3&S4&S5);destruct item_strides as(T1&T2&T3).
set(hi:=n6)in*.
assert(Tail:Yl9w C slot root start closing(1+(YA(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(YlA0 C slot root start _ _(part_ok _ _ E6))]. }
pose proof(bank_recover C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate) (Env _ _ _ _ _ recovery_entry E1)(part_ok _ _ E4)Cap)as Rec.
pose proof(YlA1 C hi slot root start eh _ _ _ _ Rec(Yl9z C hi slot root start))as Rec2.
pose proof(YlA1 C hi slot root start eg _ _ _ _ Rec2(Yl9z C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(bank_seq C hi slot root start _ _ _ _ Rec3 Tail(part_ok _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(YlA0 C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(YlA0 C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(zero_open C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(Y1S C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with|-context[YA ?p]=>let v:=eval vm_compute in(YA p)in change(YA p)with v end.
lia.
Qed.
Local Opaque YZK YMS YAf.
Theorem low_rate_ok n:low_rate C m=Some n ->Ybt C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold low_rate in Q;destruct(cheap_item C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok k I)as Item.
set(l:=YA YMS+(YA YMS+k)*Yko 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)YZK) ->Ybt C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(YkgF C root start k Item). }
exact(paid_quote_ok C(Yrk m) (YaI m) (YkgH C m) (loop_mark l)root start(YTh root start m Env)Env(YkgM root start C m Env)60%nat YZK n N1 Q).
Qed.
End Low.
  Definition YlA6 d:list(mlstring*N):=(strlit "destroy_storage",d)::List.tl Yfd.
Definition YlA7:N:=10^14.
Definition YlA8:N:=45*10^13.
Definition low_flat:N:=6968872646136526584954.
Lemma low_checked:YdF(low_rate YlA8(Yke8(YlA6 YlA7)))low_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque low_rate Yke8.
  Theorem delegation_low {F}(start:state 64 F)C n:YdF(low_rate C(Yke8(YlA6 YlA7)))n=true ->List.Forall(YaW(Yh guestFn_set_delegation)start)(YlA6 YlA7) ->Ybt C(Yh guestFn_set_delegation)start(Yh guestFn_set_delegation)n.
Proof.
intros Q G;refine(low_rate_ok(Yh guestFn_set_delegation)start C(Yke8(YlA6 YlA7))_ n(YdT _ _ Q)).
exact(YkeB _ _ _(YDH(Yh guestFn_set_delegation)start(YlA6 YlA7)G)).
Qed.
End QdXG.
Module QdXH.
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
Import QN QT QaQ QJ QG QaT Qlc QbY QaF1 QiF Qab.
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
Import QN QT QG Qem QeN Qcl Qcn Qfl QJ Qcg.
Import QdPO Qjq QjS QdKq Qcl Qfl QJ.
Import Qcn FrameIterationWork QrL.
Open Scope N_scope.
Import Qxm QjS QKA QdUH QrU Qjq QdXG.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
  Lemma marked_checked:YdF(low_rate YlA8(Yke8 Yj0))low_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlA9:YdF(low_rate lean_rate(Yke8 Yj0))low_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Yke8.
Theorem delegation_at_rate C n:YdF(low_rate C(Yke8 Yj0))n=true ->Ykgy ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)n).
Proof.
intros Q O;refine(Ya8 _ _ _(Yab _ _ O Yl4O));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YaW(Yh guestFn_set_delegation)s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yh guestFn_set_delegation)s C(Yke8 Yj0)_ n(YdT _ _ Q)s(reached_root _ _)).
exact(YkeB _ _ _(YDH(Yh guestFn_set_delegation)s Yj0 Gm)).
Qed.
Theorem YlAA:Ykgy ->covered_starts(fun _ _ s0 k=>Ybt lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)low_flat).
Proof. exact(delegation_at_rate _ _ YlA9). Qed.
End QdXH.
Module QdXI.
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
Import Qat Qa9 QaQ Qfk QaM Qcv QY QJ Qab QQ Qak QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QGg QFF QaW QfA Qyp QqO QPI QuY QSB QvG QY QkV.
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
Import QG QN QQ QaM QqO QcJ Qak QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QJ QY QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM Qak QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 Qay Qao QaP.
Import QaX QaW QWA QPM Qb1J Qhv Qcl Qcn QcR Qej QrC QTO QdOp QdPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY QdOu QdOv QdOt QdOy QdPN Qcg Qff QdOx QdPO Qjq QjS Qfl QdLF QdPP QdPV Qak QbY QFv QdPb QdSd QdW4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5 QdWn.
Import QdWp QdWu QdWt Qvu QdWx QCZ QhT.
Import QdWz QdX9 QdXA QrC QdXC QdXD QdWB QKA QdXG QdXH QrL Qsp QdVh.
Theorem tx_frame_seed:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yae sys ->Ybt tx_rate Yae sys(Yh guestFn_run_frames)joint_frames_total) /\ Ybt tx_rate QG.entry_call start(Yh guestFn_set_delegation)QdXG.low_flat).
Proof.
intros A C;refine(Ya8 _ _ _(Yab _ _(joint_frames_hold A C)(YlAA(YkhS(Ykgz(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R&D);split.
- intros sys Root;refine(Yl9e _ _ _ _ _(R sys Root));vm_compute;reflexivity.
- refine(Yl9e _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Definition sign_tx:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y5O)::signed_list).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QdXG.low_flat)]).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj sign_tx)pre_seed chain_names with Some l=>l|None=>[]end.
Lemma pre_rows_are:row_table[] (Yjj sign_tx)pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Definition pre_plain:=deep_quote Ykq6 del_paid_price(YJX tx_loops(Yjj sign_tx)) (Yjj sign_tx) (Ybh pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:N:=Eval vm_compute in match row_price[] (Yjj sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YZ6(row_price[] (Yjj sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YA YbgB+(merge_base+0)+exit_fee).
Definition small_entry:N:=Eval vm_compute in 1+(YA Ybb+(fixed_builder+0)+small_exit).
Definition both_bytes:=scan_byte+merge_byte.
Definition small_quote:=surcharge small_entry pre_plain(Yjj sign_tx) (Ybh pre_rows).
Definition small_flat:N:=Eval vm_compute in match small_quote Yae with Some n=>n|None=>0 end.
Lemma YlAB:YZ6(small_quote Yae)small_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjj Ysn message_rows row_table row_price row_quote YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy del_paid_price deep_quote.
Theorem both_local:List.Forall(YaW QG.entry_call start)Ysn ->Ybt tx_rate QG.entry_call start(Yh guestFn_set_delegation)QdXG.low_flat ->Ykre QG.entry_call start tx_loops ->YbZ QG.entry_call start(Yh guestFn_encode_receipt)receipt_price -> (forall sys s,reached QG.entry_call start Yae sys ->reached Yae sys merge_program s ->QbT.Ybq s merge_program Y5O) -> (forall sys,reached QG.entry_call start Yae sys ->Ybt tx_rate Yae sys(Yh guestFn_run_frames)joint_frames_total) ->Ybt tx_rate QG.entry_call start YMZ del_paid_price ->forall x,reached QG.entry_call start Yae x ->mapped x ->has_heap x ->forall d,Ybt tx_rate Yae x YcTh(fixed_builder+scan_byte*d) ->YbZ Yae x merge_program(merge_base+merge_byte*d) ->YdR tx_rate x Yae(small_flat+both_bytes*d).
Proof.
intros G Rows Loops Receipt Merge Frames Sweep x Rx Mx Hx d Builder Cheap.
assert(Gl:List.Forall(YaW Yae x)sign_tx).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt6(YktA _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykt7 _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply signed_list_ok;refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yae x sign_tx Gl)as E.
assert(Seed:YcM tx_rate Yae x(Ybh pre_seed))by exact(YktG _ _ _ _ _ _ _ Yl1e(Frames x Rx) (YktG _ _ _[]_ _ _ Yfud(YlS _ _ _ _ _ _ _ Rx Rows) (YktH _ _ _))).
pose proof(Ykrg tx_rate Yae x[] (Yjj sign_tx)_ E(List.Forall_nil _)pre_seed pre_rows Seed pre_rows_are)as Paid.
assert(Marked:forall p,Ykq6 p=true ->Ybt tx_rate Yae x p del_paid_price).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl8M in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ybt tx_rate Yae x p n).
{ exact(deep_quote_ok Ykq6 del_paid_price _ _(Ybh pre_rows)400%nat tx_rate Yae x(YUx Yae x tx_loops(Yjj sign_tx)E(YktE _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ybt tx_rate Yae x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ybt tx_rate Yae x short_exit exit_fee).
{ exact(Ykrf tx_rate Yae x[] (Yjj sign_tx) []short_exit exit_fee E(List.Forall_nil _) (YktH _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ybt tx_rate Yae x merge_exit(small_exit+merge_byte*d)).
{ eapply Y1S;[refine(paid_seq _ _ _ YbgB short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_base+merge_byte*d)0).
+intros ps body rt H;pose proof Ykt7 as D;rewrite H in D;injection D as ->.
exact(Yri tx_rate Yae x merge_program(merge_base+merge_byte*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,YbgB;lia. }
eapply Y1S;[refine(paid_seq _ _ _ Ybb merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(fixed_builder+scan_byte*d)0).
+intros ps body rt H;pose proof Ykt8 as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YA Ybb+(fixed_builder+0)+small_exit)).
unfold Ybb,both_bytes;rewrite N.mul_add_distr_r;lia. }
exact(surcharge_ok small_entry pre_plain _ _ _ _ _ _ Plain E Paid Body Yae small_flat(some_value _ _ YlAB)x(reached_root _ _)Mx Hx).
Qed.
End Transaction.
Import QdVh.
Definition both_rate:=tx_rate+both_bytes.
Definition YlAC:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:N:=Eval vm_compute in match row_price[] (Yjj Ysn)YlAC YdC with Some n=>n|None=>0 end.
Definition both_transactions_price:N:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma YlAD:YZ6(row_price[] (Yjj Ysn)YlAC YdC)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(YaW QG.entry_call start)Ysn ->Ybt both_rate QG.entry_call start Yae small_flat ->Ybt both_rate QG.entry_call start YdC both_iteration_flat.
Proof.
intros G P;refine(Ykrf both_rate QG.entry_call start[] (Yjj Ysn)YlAC YdC both_iteration_flat(YBK _ _ _ G) (List.Forall_nil _)_(some_value _ _ YlAD)).
refine(YktG _ _ _ _ _ _ _ Ykt9 P(YktG _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(YktH _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YGH decode_rate both_rate _ _ _ _ _ Ms Hs(QdWB.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Theorem YlAE:YjL YFC YE1 ->YK2 ->phase_ok Transactions both_transactions_price.
Proof.
intros G Bl;assert(D:Yksu)by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
rewrite<-both_price_is;apply arena_loop_covered.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Ykry G Bl)(Yab _ _ covered_row_counts(Yab _ _ covered_receipt(Yab _ _(transaction_merge_work Ycn Yei)(Yab _ _(transaction_builder_delta Ycn Yei)(Yab _ _(Yab _ _(transaction_merge_delta Ycn Yei)D)(Yab _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k(Facts& (L&_) &Counts&Receipt&Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(Yl9s tx_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta;refine(both_local _ M L Rows(tx_loops_ok _ M Counts Dels L)Receipt Merge Frames Sweep x Rx Mx Hx d(Bld x Rx d _)_).
- intros z Rz;exact(Delta(Ycw 1 z)(Yg3 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.
Print both_iteration_flat.
End QdXI.
Module QdXJ.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab Qaw Qcy Qb6 Qai QeN Qso Qwq QsZ QPV.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcn QcR Q7t Qe4.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qad Qcc Qar Qcz Qcg Qff QdJ6 QrN QnR QdJs.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJu QdWi.
Local Opaque QdWi.receipt_extra Ym4 YSV.
Import Qad Qar QdPc QdPd QFv Qcz QdJu QdSd QdPb Qjq QjS QdWj.
Theorem YlAF {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yww u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yld system_mark start u Yww 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(Ytr u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem YlAG {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YkYZ u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yld YkYg start u YkYZ 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(Ytr u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem requests_rated_small C s c t:Yyx C(Yh guestFn_process_unchecked_system_transaction)s ->YkYq s=Some c ->YkYp c=Some t ->phase_ok Requests(200+QdWi.receipt_extra+t+C*251658241).
Proof.
intros S Qc Qt;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _ QdJ6.covered_table S))).
intros input ctxt s0 k((D&Facts) & (Env&Sys)).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _(QdWj.requests_paid C _ _ Env c t(checked_paid C _ _ Env s c Sys Qc)Qt)u r z j At Mu(YkYh _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(YlAG _ u M B U P At));lia.
Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdWi.receipt_extra+QdPd.requests_tail+heap_rate*251658241.
Lemma requests_price_is:200+QdWi.receipt_extra+QdPd.requests_tail+heap_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjL YFC YE1 ->YK2 ->YktK ->YktJ ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small heap_rate system_flat QdPd.requests_checked QdPd.requests_tail(system_paid G Bl M B) (some_value _ _(proj1 QdPd.YktN)) (some_value _ _(proj2 QdPd.YktN))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+heap_rate*251658241.
Lemma small_system_eq:system_flat+heap_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:YjL YFC YE1 ->YK2 ->YktK ->YktJ ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _ Sys u r z j At Mu(YktL _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ heap_rate(YlAF _ u M B U P At));lia.
Qed.
End QdXJ.
Module QdXK.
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
Import QT QN QJ QbY Qdc QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ Qaf Qow QOD QaQ Qha Qef QhA Qkb QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh Qaf QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qem QeN Qcl Qcn Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg QXS Q8E QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR QhT.
Import Qab Qaf QdPy QdQ9 QCZ QdPx QdPz QdQ0 Q8E QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdQA QdTl QXS QdTm QdWs QvJ.
Definition system_tail:N:=tail_joint economical_price.
Definition system_builder_literal:N:=Eval vm_compute in YRn system_tail.
Lemma system_builder_literal_eq:YRn system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->YdR C s p b ->YdR C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A&B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->Ybt witness_rate sys_body sys(Yh guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ joint_system_tables economical_rate))).
intros input ctxt s0 k(Facts&Tables&Rate)sys Root s At Ms Hs.
change(reached sys_body sys YhQ s)in At;change(YdR witness_rate s YhQ system_builder_literal).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
destruct(Tables sys Root)as(Accounts&Outer).
destruct(system_builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
refine(YkvE witness_rate z economical_price Mz Hz(Outer z Az)_).
exact(YlS _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
Qed.
Print system_builder_literal.
End QdXK.
Module QdXL.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import Qsj QlT Qyj Qaw QGg QFF QSB QvG.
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
Import QG QN QaM QcJ QJ Qab Qaw Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QG QN QJ QaT Qat Qas Qab ProtectedGlobal Qaw QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qcy Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy QFv Qcg Qff QdOx QdPO Qjq QjS Qfl QdLF QdPP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb Qcy.
  Import QLl QdXJ QdPc QdPd QdJu QCZ QdQA QdQ0 QdWi QdXK QvJ QKA.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yww sys ->Ybt lean_rate Yww sys YcTh QdXK.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(Ya8 _ _ _ QdXK.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YGH witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",QdXK.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yjj system_list)system_rows Yww with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yjj system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YZ6(row_price[] (Yjj system_list)system_rows Yww)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yjj Ysn low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(YaW QG.entry_call start)Ysn ->YcM lean_rate QG.entry_call start(Ybh low_rows) -> (forall sys,reached QG.entry_call start Yww sys ->YbZ Yww sys merge_program Y5O) -> (forall sys,reached QG.entry_call start Yww sys ->Ybt lean_rate Yww sys YcTh QdXK.system_builder_literal) ->Ybt lean_rate QG.entry_call start Yww system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(YaW Yww x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt7(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yww x system_list Gl)as E.
assert(Seed:YcM lean_rate Yww x(Ybh system_seed))by exact(YktG _ _ _ _ _ _ _ Ykt8(Builder x Rx) (YktD _ _ _ _ Rx _ _ Rows)).
pose proof(Ykrg lean_rate Yww x[] (Yjj system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Ykrf lean_rate Yww x[] (Yjj system_list)system_rows Yww system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:YjL YFC YE1 ->YK2 ->YktK ->precise_builder ->Yyx lean_rate Yww system_flat.
Proof.
intros G Bl M B;refine(Ya8 _ _ _(Yab _ _(low_lists G Bl)(Yab _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
Definition checked_small:N:=Eval vm_compute in YktM(YkYq system_flat).
Definition tail_small:N:=Eval vm_compute in YktM(YkYp checked_small).
Lemma small_computed:YZ6(YkYq system_flat)checked_small=true/\YZ6(YkYp checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdWi.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QdWi.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjL YFC YE1 ->YK2 ->YktK ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:YjL YFC YE1 ->YK2 ->YktK ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _ Sys u r z j At Mu(YktL _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(YlAF _ u M B U P At));lia.
Qed.
End QdXL.
Module QdXM.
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
Import QT QU QQ Qac QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QbP8 QED Qab3 QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN Qdo QaM QaIw Qd0 QdR7 QJ.
Import QdR8 SiteTracker QsI Qe0.
Import QdR9 QYg QbT Qbn Qao QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YA loop+(YA loop+price)*5719505.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:mapped start ->YbZ root start body price ->reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->n<=5719505 ->Ybq s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n/\n-j<=d).
assert(Base:I s 5719505)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=5719505)in Cap;lia]]]).
intros r t k Run Good W.
refine(Yos YA withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site&Nw&j&Iw&Bound&Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yc8l x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End QdXM.
Module QdXN.
Import Qbg Qai Qaa.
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
Import QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QXC QRu QX5 QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ Qc4 QJ QN QjP QED Qat QiN QZ Qaa Qas QG Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQr SiteTracker QsI Qe0 QbPN.
Import QdSZ QdSa QdRD QdSY QbT Qu6 Qao QdXM.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YbZ wb s(Yh guestFn_create_ether)wd_credit_price ->YbZ wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->Ybq s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply Yxw.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0n start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yxw _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QdXN.
