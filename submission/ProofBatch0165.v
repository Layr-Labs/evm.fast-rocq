From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0002 ProofBatch0001 ProofBatch0006 ProofBatch0155 ProofBatch0164 ProofBatch0154 ProofBatch0010 ProofBatch0119 ProofBatch0120 ProofBatch0161 ProofBatch0014 ProofBatch0007 ProofBatch0044 ProofBatch0034 ProofBatch0013 ProofBatch0039 ProofBatch0041 ProofBatch0043 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0020 ProofBatch0011 ProofBatch0021 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0156 ProofBatch0157 ProofBatch0025 ProofBatch0026 ProofBatch0163 ProofBatch0012 ProofBatch0023 ProofBatch0159 ProofBatch0009 ProofBatch0008 ProofBatch0024 ProofBatch0158 ProofBatch0128 ProofBatch0125 ProofBatch0114 ProofBatch0091 ProofBatch0122 ProofBatch0104 ProofBatch0054 ProofBatch0090 ProofBatch0092 ProofBatch0057 ProofBatch0077 ProofBatch0089 ProofBatch0081 ProofBatch0124 ProofBatch0123 ProofBatch0126 ProofBatch0118 ProofBatch0076 ProofBatch0087 ProofBatch0053 ProofBatch0047 ProofBatch0127 ProofBatch0093 ProofBatch0058 ProofBatch0129 ProofBatch0067 ProofBatch0059 ProofBatch0066 ProofBatch0036 ProofBatch0037 ProofBatch0088 ProofBatch0138 ProofBatch0080 ProofBatch0095 ProofBatch0078 ProofBatch0132 ProofBatch0131 ProofBatch0106 ProofBatch0083 ProofBatch0056 ProofBatch0084 ProofBatch0085 ProofBatch0055 ProofBatch0051 ProofBatch0046 ProofBatch0073 ProofBatch0052 ProofBatch0040 ProofBatch0064 ProofBatch0082 ProofBatch0028 ProofBatch0062 ProofBatch0121 ProofBatch0061 ProofBatch0133 ProofBatch0072 ProofBatch0160 ProofBatch0145 ProofBatch0134 ProofBatch0099 ProofBatch0068 ProofBatch0098 ProofBatch0100 ProofBatch0139 ProofBatch0140 ProofBatch0142 ProofBatch0116 ProofBatch0086 ProofBatch0146 ProofBatch0144 ProofBatch0029 ProofBatch0032 ProofBatch0038 ProofBatch0162 ProofBatch0049 ProofBatch0071 ProofBatch0097 ProofBatch0079 ProofBatch0060 ProofBatch0102 ProofBatch0096 ProofBatch0103 ProofBatch0094 ProofBatch0143 ProofBatch0101 ProofBatch0069 ProofBatch0111 ProofBatch0109 ProofBatch0070 ProofBatch0075 ProofBatch0130 ProofBatch0141 ProofBatch0030 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0148 ProofBatch0074 ProofBatch0137 ProofBatch0117 ProofBatch0115 ProofBatch0135 ProofBatch0105 ProofBatch0113 ProofBatch0136 ProofBatch0149 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia FunctionalExtensionality PropExtensionality.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From InitE Require Parameters.
Module QdbX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QdKZ QdKY QdKa QcL Qc6 QdbR QdbU QdbW.
Import QdbO QdbQ QdbS QdIq QdZd QdbV QbY.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(res,t) ->res<>Some TimeOut ->source_work YF(snd Yis)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yis,s)=evaluate(other,s))by(apply Ym2;exact G).
rewrite A in E.
destruct(YaD YF other s)as[k K].
assert(B:@Yb9 F YF other other_price)by exact(YeF _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdbO QdbQ QdbS.
Lemma scan_floor:floor_ok(snd Yis)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Hypothesis Fits:price<=54400000000000/\ 2600000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+26)/26.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Yv7 s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan s=Some k ->k+owed C r t<=YF witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykdh C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YeC _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YF witness_scan<=100000000000*due mode).
{ assert(S:YF witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Yv7 z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+171)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YF witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YF witness_scan<=100000000000*QdbR.due mode u).
{ unfold QdbR.due;unfold due in Bill;destruct(mode=?1);[exact Bill|].
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeK(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlHH(dec_clock z)u j Md U Map Body J).
assert(Small:YF witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YF witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+26))26 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(QdbR.due mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdbX.
Module QdbY.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL Qmb QsF QdIn QdZV QdZZ QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZb.
Definition string_item:spec:=fun _ _ kx kr=> (forall k,k<=item_cost ->kx k) /\ (forall v w' k,k<=1000 ->kr v w' k) /\ (forall p n t w' k,k<=item_cost ->kr(panSem.RStruct[ValWord(n2w 1);p;n;t])w' k).
Lemma item_decl:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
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
End QdbY.
Module QdbZ.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ QsF QdIn QdZV QdZZ QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZb QdbY QdTp QdZd.
Definition pair_piece:prog 64:=match Yh guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ q _)_))))))=>q|_=>Skip end.
Definition fee f:=match YaN capped_prices(strlit f)with Some n=>n|None=>0 end.
Definition nib:=Eval vm_compute in fee "compact_to_nibbles".
Definition leaf:=Eval vm_compute in fee "node_new_leaf".
Definition scratch:=Eval vm_compute in fee "scratch_alloc".
Print nib. Print leaf. Print scratch.
Definition charges:specs:=[(strlit "rlp_item",string_item);(strlit "mpt_fail",fails 10); (strlit "compact_to_nibbles",Yfq nib);(strlit "node_new_leaf",Yfq leaf);(strlit "scratch_alloc",Yfq scratch)].
Theorem charges_ok F:@specs_ok F charges.
Proof.
apply specs_cons;[exact(string_ok F)|apply specs_cons;[exact(mpt_fail_ok F)|]].
assert(Dcompact_to_nibbles:exists ps sh,FLOOKUP Yi(strlit "compact_to_nibbles")=Some(ps,(Yh guestFn_compact_to_nibbles,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dcompact_to_nibbles as(pscompact_to_nibbles&shcompact_to_nibbles&Dcompact_to_nibbles).
apply specs_cons;[refine(YuY F _ _ _ _ _ Dcompact_to_nibbles(capped_prices_sound F _ _ _ _ _ Dcompact_to_nibbles _));vm_compute;reflexivity|].
assert(Dnode_new_leaf:exists ps sh,FLOOKUP Yi(strlit "node_new_leaf")=Some(ps,(Yh guestFn_node_new_leaf,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dnode_new_leaf as(psnode_new_leaf&shnode_new_leaf&Dnode_new_leaf).
apply specs_cons;[refine(YuY F _ _ _ _ _ Dnode_new_leaf(capped_prices_sound F _ _ _ _ _ Dnode_new_leaf _));vm_compute;reflexivity|].
assert(Dscratch_alloc:exists ps sh,FLOOKUP Yi(strlit "scratch_alloc")=Some(ps,(Yh guestFn_scratch_alloc,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dscratch_alloc as(psscratch_alloc&shscratch_alloc&Dscratch_alloc).
apply specs_cons;[refine(YuY F _ _ _ _ _ Dscratch_alloc(capped_prices_sound F _ _ _ _ _ Dscratch_alloc _));vm_compute;reflexivity|].
apply specs_nil.
Qed.
Definition pair_fee:=item_cost+nib+leaf+scratch+10000.
Ltac field_case:=match goal with|-context[EL ?i ?xs]=>is_var xs;destruct(EL i xs)as[[?]|?|? ?]end.
Theorem pair_budget F:@Yb9 F YF pair_piece pair_fee.
Proof.
refine(YqD F charges 40 _[]_(charges_ok F)_).
intros vs w L;destruct vs;[|discriminate].
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Yfq,priced|field_case].
all:unfold after,pair_fee in*;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;lia|intro Bad;vm_compute in Bad;discriminate].
Qed.
End QdbZ.
Module Qdba.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW Qmb QbQ QsF QdIn QdZV QdZZ QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZb QdbY QdbZ QmH QJ QdIq QdZd.
Definition at_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some pair_fee else None|_=>None end.
Definition no_loop(_:exp 64)(_:prog 64):option N:=None.
Definition step_fee:N:=Eval vm_compute in match region_quote at_pair no_loop(YaN QdZd.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print step_fee.
Lemma step_checked:region_quote at_pair no_loop(YaN QdZd.capped_prices) (Yh guestFn__decode_step)=Some step_fee/\ marked_regions at_pair(Yh guestFn__decode_step)=[(pair_piece,pair_fee)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem step_work F:@Yb9 F YF(Yh guestFn__decode_step)step_fee.
Proof.
destruct step_checked as(Q&Mark).
intros s r t k M.
refine(Y4f at_pair no_loop(YaN QdZd.capped_prices) (fun _(_:state 64 F)=>True) (fun _=>true)_ _ _ _ _ _ Q s r t k I M).
- intros;exact I.
- intros f ps b sh n D P u v w j _;exact(QdZd.capped_prices_sound F _ _ _ _ _ D P u v w j).
- apply YSN;intros q n In;rewrite Mark in In;destruct In as[Eq|[]];injection Eq as<- <-.
intros u v w j _;exact(pair_budget F u v w j).
- vm_compute;repeat split.
Qed.
End Qdba.
Module Qdbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QbQ QdKZ QdKY QcL Qc6.
Import panProps.
Import QdbO QdbQ QdbS QdbX QbY.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yeh C(set_var key v s)q n) ->Yeh C s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yeh C s p a ->Yeh C s(Seq p(panLang.Return e)) (1+(a+YF(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YF(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YF(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YF(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIq QdZd Qdba QoO.
Definition pair_table:=QdZd.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Ydp F(YaN pair_table).
Proof.
unfold pair_table;refine(YlN _ _ _ _ _ _(QdZd.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Ydr(YaN pair_table)(snd Yis)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Ydr(YaN pair_table)(snd Yis)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=2600000000000.
Definition body_allowance C:=YF witness_scan+28*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbA hp fp sp ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=54400000000000/\ 2600000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yeh C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yeh _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybv(n2w 0) /\ Ya entry YeK(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Yv7 s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 545 in L;nia.
- exact(fun R=>proj2(YeC witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YF ?p] =>let x:=eval vm_compute in(YF p)in change(YF p)with x end;lia.
Qed.
End Qdbb.
Module Qdbc.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcH Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcj Qas QcL Qdbb QcN QcO Qdq.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ybn _ _ _(Yae _ _ Ygi YcE)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:Y7 u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End Qdbc.
Module Qdbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QfC QbQ QcL.
Import panProps.
Import QbY QfM QdIq Qdbb.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import Qdbc QcN QcO QJ QG.
Definition from_base:N:=78970446031453.
Definition decode_base:N:=78970446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",72800000000158);(strlit "_decode_witness_node_mpt",72800000000125); (core_name,72800000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu funded_prices)).
Proof.
refine(Ybn _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(YkVO witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply YdP;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Yz8.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End Qdbd.
Module Qdbe.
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
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QyA QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QyA QBR QB3 QfM QzC Qdbd Qdbb.
Definition ws_prices:=paid_table(over Yke7)funded_prices Yke9.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu ws_layers)).
Proof.
refine(Ybn _ _ _(Yae _ _ Yke8 funded_environment)).
intros input ctxt s0 k(E&R).
exact(YkVO witness_rate _ _ _ Yke9 E _ _ R ws_checked).
Qed.
Import QcL Qfc FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJn QdIp.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over Yke7)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu hot_layers)).
Proof.
refine(Ybn _ _ _(Yae _ _ Yke8 ws_environment)).
intros input ctxt s0 k(E&R).
refine(YkVO witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply Yz8;[exact R|].
intros ps p sh L;rewrite QdIp.alloc_lookup in L;injection L as _<- _;apply QdJn.alloc_paid.
Qed.
Definition sstore:=Eval vm_compute in match Ybu hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ybu hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Print sstore. Print sload.
Lemma hot_prices_checked:Ybu hot_layers(strlit "op_sstore")=Some sstore/\ Ybu hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import QiX.
Definition hot_rows:list YbU:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
End Qdbe.
Module Qdbf.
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
Definition fee_rate:N:=67000000000000.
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
End Qdbf.
Module Qdbg.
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
Import Qdbf QdYT QdYs QdXn Qfc QdW QdYr.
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
End Qdbg.
Module Qdbh.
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
  Import QdYC QdYT QnI QTe QaN Qbp Qa6Y Qdbg Qdbf QdXn QbY QaA.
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
End Qdbh.
Module Qdbi.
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
  Import Qdbh QdYT Qdbf QdYn.
Definition lean_rate:N:=67000000000000.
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
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbU:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yei(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yei(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yei(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlDR)(snd YlDR)).
Lemma check_p256:Yei(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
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
End Qdbi.
Module Qdbj.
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
Import QGX QJl QtG Qdbi.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Lemma pre_entry {F} root(start:state 64 F)n:YbF lean_rate root start run_body n ->Ycq lean_rate root start(Yeu n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)Qxb.run_decl)). subst body.
exact(P s R M H).
Qed.
End Qdbj.
Module Qdbk.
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
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->Qdbi.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ QdZP.YlDs QdYh.done_pairs_hold)QdNj.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End Qdbk.
Module Qdbl.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF Qdbb.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Qdbb.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->List.Forall(Ycq lean_rate root start)Qdbe.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Qdbe.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Qdbe.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import Qdbj QGX QtG.
Definition split_rows price m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(Qdbe.hot_rows++YkkO lean_rate m[Yeu price]).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->Yw6 root start f args out) ->List.Forall(Ycq lean_rate root start)R ->Yyg lean_rate m R split_all=Some n ->YbF lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YkiC s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YDW(YJk lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YJk in Q.
destruct(walk_ok lean_rate _ Yfb R root start A(YjR root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yb8 YlO in Yyg lean_rate m(split_rows price m)split_all.
  Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaN(Yb8 YlO)) [(dispatch_name,done_flat)]Ye2 with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaN(Yb8 YlO)) [(dispatch_name,done_flat)]Ye2=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Ycq lean_rate root start(Yeu price) -> (let m:=Yb8 gs in Yyg lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ Check).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold YkkO;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YNm[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yfb(exit_rows m)200[]Ybq.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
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
Import QdNj.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh lean_rate s YR price).
Theorem finished_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given Qdbk.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qdbe.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qdbb.witness_rate YR s(QfM.Ybu Qdbe.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,done_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO pre_new done_flat(Qdbj.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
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
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(28+revert_exit_flat))eq_refl _).
refine(YX7 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qdbl.
Module Qdbm.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX QpF QcL Qka.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 Qu4 QFx QsT QMY QMN Qta QIy QMZ QM0 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF Qdbb.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Qdbb.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->List.Forall(Ycq lean_rate root start)Qdbe.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Qdbe.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Qdbe.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import Qdbj QtG Qdbl QBj QBs.
Definition restore_given:=List.app QBj.new_given[(strlit "state_restore",YIM)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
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
Import QdNj.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh lean_rate s YR price).
Theorem finished_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given Qdbk.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qdbe.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qdbb.witness_rate YR s(QfM.Ybu Qdbe.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,done_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO pre_new done_flat(Qdbj.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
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
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(YX7 _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qdbm.
Module Qx8.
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
Import Qat QaF FrameIterationWork Qa5 QaG QaR QaI QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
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
Import QZ QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab QY Qoj QqA QN Qht QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK Qmm QcN QcO Qhq.
Import QaF FrameIterationWork Qor.
Import Qxc Qyd Qxl QwW.
Open Scope N_scope.
Import Qx6 Qjl.
Import QeD Qet QfS Qa3 QfE QwW Qxl Qor SiteTracker QCL QhM QU2 Qv0 IRBackCapBuilderShift Qri.
Import Qa6g QdYC QdYD QdYE QdN3 QdN4 QdYK QdYN QdYS.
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
  Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_alt_bn128_pairing_check"].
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
destruct(YoH(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h YmG e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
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
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YWA 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YxH 3 _ _ _ _ At)(YCv 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YxH 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qx8.
Module Qdbn.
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
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QdW Qf5 QcL.
Import words.
Import QGX QJl Qta Qdbi.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0.
  Import QNz.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=YkeL trie_given(YFW trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaN leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaN leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app YlO[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(Yb8 extras)sharp_rows)Yfb 100%nat[] (Yh guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=Yff lean_rate(known(Yb8 extras)sharp_rows)Yfb 200 names[(strlit "ws_get_account_optional",([top],66322741437990));Yeu pre_new].
End Qdbn.
Module Qdbo.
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
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF Qdbb.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Qdbb.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->List.Forall(Ycq lean_rate root start)Qdbe.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Qdbe.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Qdbe.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(Qdbe.hot_rows++Ykf0 lean_rate m).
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
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=Yb8 gs in Yyg lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ Check).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykf2 _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YNm[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yfb(exit_rows m)200[]Ybq.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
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
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaN(Yb8 YlO)) [(dispatch_name,mark_flat)]Ye2=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->YAy lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _ Given(Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qdbe.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qdbb.witness_rate YR s(QfM.Ybu Qdbe.hot_layers)).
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
End Qdbo.
Module Qdbp.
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
Import QG Qg1 QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN Qgr QaR QbY.
Import Qc6 QJ.
Import QkB Qfc FrameIterationWork.
Import QiX QcL.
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
Import Qbb QT Qao QQ Qa6 QuP QbY Qab.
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
Import QG Qg1 QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN Qgr QaR QbY.
Import Qc6 QJ.
Import QkB Qfc FrameIterationWork.
Import QiX QcL Qf5 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Import Qcn Qc6.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbE s t j ->j+rate*room t<=price+rate*room s).
End Qdbp.
Module Qdbq.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qak Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QgA QyY Qet.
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
Import QG Qg1 Qfg QcU QY QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qdq Qfe Qa3 Qdu Qc6 QcL QfM QtY Qtw.
Import Qtw.
Open Scope N_scope.
Import ListNotations.
Import Qn9 Qka QI3 QNJ Qfg Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLq QfM QMO QdUJ QdUS Qdbp QdUN QdUU QOv.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)rate cheap) ->YAy rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->YbF rate Yag sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal Yxd(Yxd+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi(Yae _ _ Split(Yae _ _ Med Cl)))(Yae _ _(Yae _ _(Yae _ _ Dear Done)Yl2D) (Yae _ _ YcE(YkfU _ 3(Yae _ _ YcE YeR)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Ye7 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkfT input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YXP cheap dear terminal rate _ _(YiE rate _ _ Yag sys YR terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdUU.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(reached_trans _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(reached_trans _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(Yl5N s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YFV _ _ _ P L)_)));lia.
Qed.
End Qdbq.
Module Qdbr.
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
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl Qdbi.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 Qdbn.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:Yei(YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdbr.
Module Qdbs.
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
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QpF QdW Qf5 QcL.
Import words.
Import QGX QJl QcN QcO QtG QdNj Quh Qdbi.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qdbj.
Import Qq0 Qdbn.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Lemma leaf_given {F} root(start:state 64 F):Ya9 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya9 root start)trie_given).
{ constructor;[refine(Yeq _ _ "trie_lookup" _ _ _(YdP _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y6D root start trie_given(YFW trie_given)(strlit "ws_account_leaf") (YPo root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya9 root start)extras ->Ycq lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yi1 root start extras G) (YjR root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Qdbr QdUS.
Theorem quick_given quick_price(checked:Yei(YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YjJ Yfe ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _ G(Yae _ _ Ywz Qdbk.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya9 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YkkP YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price Gm _(YeG _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ynw;[exact(Yi1 _ _ _ Gm)|apply YjR|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdbs.
Module Qdbt.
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
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl Qdbi.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 Qdbn.
Definition quick_price:N:=Eval vm_compute in match YiY account_rates lean_rate extras[84;85;240;245]paid_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:Yei(YiY account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdbt.
Module Qdbu.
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
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QpF QdW Qf5 QcL.
Import words.
Import QGX QJl Qn9 QcN QcO QtG QdNj Quh Qdbi.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qdbj.
Import Qq0 Qdbn.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Lemma leaf_given {F} root(start:state 64 F):Ya9 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya9 root start)trie_given).
{ constructor;[refine(Yeq _ _ "trie_lookup" _ _ _(YdP _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y6D root start trie_given(YFW trie_given)(strlit "ws_account_leaf") (YPo root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya9 root start)extras ->Ycq lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yi1 root start extras G) (YjR root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:Yei(YiY account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true):YjJ Yfe ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _ G(Yae _ _ Ywz Qdbk.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya9 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YkkP YR s account_rates lean_rate extras[84;85;240;245]paid_ranges quick_price Gm _(YeG _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ynw;[exact(Yi1 _ _ _ Gm)|apply YjR|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdbu.
Module Qdbv.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork Qbe QbP.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT QN QaA Qa6 QuP QbY.
Import QdW Qf5 QcL QJl Qdbi Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import QbP Qe7 QfA QbQ.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI Qbe QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QI3 Qfg QOK Qdbi.
Import QO8 Qvd Qny Qmy Qii QnI Qnx.
Import QPX.
Import Base.
Import list.
Import QN QT Qbe QbQ QdW Qfc Qxb Qii Qf5 Qnx QnI Qmy Qln Qny QbP QoU QrR Qrj.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QaR Qe3 QaA QbY QbP QT QN QdW Qbe QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition quick_low:YoP:=Yqd|+(strlit"u256_divmod",Yl4Z)|+(strlit"u256_div",Yl4b)|+(strlit"u256_mod",Yl4f)|+(strlit"u256_mulmod",YQI)|+(strlit"u256_addmod",YQI)|+(strlit"fn_mul",Yl4l)|+(strlit"trie_lookup",QNz.trie_lookup_price).
Lemma quick_low_env F:@Ydp F(YaN quick_low).
Proof.
unfold quick_low.
refine(Yy0 _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(QNz.trie_lookup_work F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl4m F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Yl4k F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Yl4j F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl4g F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl4c F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl4a F)]].
exact(@YHT F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(YkVm trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply YkVo;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YQS F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known Yb8 all_loops Yl4t.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(Yb8 P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in Yl4t(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(Ya9 root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Yi1 root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YCW root start op_loops.
Proof.
exact(YkUe root start _(Yl4u F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End Qdbv.
Module Qdbw.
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
Import QU QT Qap QQ QN QbQ Qbu QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import panSem panProps.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QbQ QJs QHK Qii QJi Qbu QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QAQ QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX.
Import Qbb QT QN QQ Qap QaA Qa6 QuP QbY.
Import QU.
Import Qc6 QdW Qf5 QcL QJl Qn9 QdNj Qdbi Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QU Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb Qdu Qc6 QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 QI3 QNJ Qfg QOK Qdbi.
Import QO8 Qvd Qny Qii QnI.
Import Base.
Import Qbu Qap QN QT QU QQ QbQ QdW Qfc Qii Qf5 QnI Qny QoU QrR Qrj.
Import Lia List.
Import QdW Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd QEu Qkr QmN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=YeA f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=YeA f(strlit "alloc")||YeA f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAE.YHN evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAE.YDd evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YHN evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(YdD f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YHN evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(YdD f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAE.YDd evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(YdD f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAE.YDd evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAE.YHN evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAE.YDd evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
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
Lemma eats_seq p q b:still p=true ->QcL.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(Yl50 p s u _ St L S)as X;discriminate X.
- destruct(YeC p s u None Fl M H L eq_refl)as(X&Y).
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
match type of B with evaluate(_,?en)=_=>destruct(Y87 en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YI _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:QcL.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(YeC p s t r Ok M H E(YTe r S));split;[lia|assumption]. Qed.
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
Definition grow_flat:N:=Eval vm_compute in match YaN Yqd(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yb9 F YF(Yh guestFn_htab_grow)grow_flat.
Proof. refine(YkeB Yqd "htab_grow" _ _ YHT _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Ybx lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(YdD m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End Qdbw.
Module Q2B.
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
Import QaR Qe3 QaA QbY Qap QT QN QdW QhL Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import Q0L Q0S.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YlHJ {F} (s:state 64 F)y o x:x<>y ->FLOOKUP(res_var(locals s) (y,o))x=FLOOKUP(locals s)x.
Proof. intro D;destruct o;cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite finite_map.DOMSUB_FLOOKUP_THM];destruct(decide _);first[congruence|reflexivity]. Qed.
Lemma YlHK {F} (s:state 64 F)y v:FLOOKUP(locals(set_kvar Local y v s))y=Some v.
Proof. change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YlHL {F} (s:state 64 F)y v x:x<>y ->FLOOKUP(locals(set_kvar Local y v s))x=FLOOKUP(locals s)x.
Proof. intro D;change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YlHM c n k:k=n ->Ykc2 c k(addc c n).
Proof. intros ->;apply Ykc4. Qed.
Section Sound.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Hypothesis Gs:forall f,@spec_ok F f(G f).
Lemma YlHN s f(vs:list(panSem.v 64))body ls rt r t k:mapped s ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YF body(set_locals ls(dec_clock s))=Some k -> (exists ps,FLOOKUP Yi f=Some(ps,(body,rt))) /\(forall n,fst(G f)=Some n ->k<=n) /\(forall z v,snd(G f)=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
Proof.
intros M L E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
split;[exists ps;reflexivity|].
refine(Gs f ps b sh D vs(set_locals _(dec_clock s))r t k M eq_refl _ E Nt W).
clear -Sh;induction Sh;constructor;assumption.
Qed.
Section Loop.
Variable q:prog 64.
Variable e:exp 64.
Variable W:zenv ->cost ->option(list(zenv*cost)).
Hypothesis Ws:forall l c out s r t k,W l c=Some out ->mapped s ->holds l s ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YF q s=Some k ->concl B c out r t k.
Hypothesis St:stable J W e=true.
Lemma YlHO s r t k:evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While e q)s=Some k -> (exists v,eval s e=Some v/\forall w,v<>ValWord w) \/eval s e=None \/exists w,eval s e=Some(ValWord w) /\ ((w=n2w 0/\r=None/\t=s/\k=YF(While e q)) \/ (w<>n2w 0/\clock s<>0/\exists o u j,evaluate(q,dec_clock s)=(o,u) /\source_work YF q(dec_clock s)=Some j/\o<>Some TimeOut/\ ((YkU o=true/\exists h,evaluate(While e q,u)=(r,t) /\source_work YF(While e q)u=Some h/\k=YF(While e q)+(j+h) /\clock u<clock s) \/ (YkU o=false/\(o=Some panSem.Break \/r=o) /\t=u/\k=YF(While e q)+j)))).
Proof.
intros E Nt Wk;rewrite YaW in Wk;cbn[work_layer]in Wk;unfold Yan in Wk.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|right;left;reflexivity].
destruct v as[[w]| |];[|left;eexists;split;[reflexivity|intros w X;discriminate X]..].
right;right;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in*.
- left;apply bool_decide_spec in Z;injection Wk as<-;injection E as<- <-;split;[exact Z|split;[reflexivity|split;[reflexivity|lia]]].
- right;split;[intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence|].
destruct(N.eqb_spec(clock s)0)as[C0|C0];cbn[negb]in*;[injection E as<- _;contradiction|split;[exact C0|]].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(q,dec_clock s))as[o u]eqn:Q.
rewrite<-?YaW in Wk.
destruct(YaD YF q(dec_clock s))as[j Jq];rewrite Jq in Wk.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
exists o,u,j;split;[reflexivity|split;[exact Jq|split;[exact Good|]]].
assert(Ck:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Q)as Lk;cbn in Lk;lia).
destruct o as[[]|];cbn[YkU]in*;first[left;split;[reflexivity|];destruct(YaD YF(While e q)u)as[h Hh];exists h;split;[exact E|split;[exact Hh|split;[|exact Ck]]];change(source_work YF(While e q)u)with(source_work YF(While e q)u)in Wk;rewrite Hh in Wk;injection Wk as<-;lia|right;split;[reflexivity|];injection E as<- <-;split;[first[left;reflexivity|right;reflexivity]|split;[reflexivity|injection Wk as<-;lia]]].
Qed.
Lemma steady n:forall s r t,clock s<n ->mapped s ->(exists j,List.In j J/\holds j s) ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->concl B None(jexits J e)r t 0.
Proof.
induction n as[|n IH]using N.peano_ind;[intros;lia|];intros s r t Ck M(j&Ij&H)E Nt.
destruct(YaD YF(While e q)s)as[k Wk].
pose proof(proj1(List.forallb_forall _ _)St j Ij)as Sj;cbv beta in Sj.
destruct(YlHO s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> &_)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false j,None);split;[|split;[exact(rf_ok j s e _ H Ev)|exact I]].
unfold jexits;apply List.in_map_iff;exists j;split;[reflexivity|apply List.filter_In;split;[exact Ij|]].
destruct(gk e j)as[[]|]eqn:Gk;try reflexivity;pose proof(gk_ok j s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
- pose proof(rf_ok j s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true j) (dec_clock s))by(exact(Ykbz _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps,W(rf e true j)None=Some ps/\List.forallb(fun b=>inJ J(fst b))ps=true).
{ destruct(gk e j)as[[]|]eqn:Gk;[|pose proof(gk_ok j s e _ _ H Ev Gk);congruence|];(destruct(W(rf e true j)None)as[ps|];[exists ps;split;[reflexivity|exact Sj]|discriminate Sj]). }
destruct Ps as(ps&Wp&In0).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&_&_&Ck2)|(Rp&Ro& -> &_)].
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&_).
refine(IH u r t ltac:(lia) (YI _ _ _ _ Q(M:mapped(dec_clock s))) (inJ_ok J _ _ Ha(proj1(List.forallb_forall _ _)In0 a Ia))E2 Nt).
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
intro Z;destruct(C Z)as(x&X&_);discriminate X.
Qed.
Lemma YlHP n:forall l c out s r t k,unroll J W e(YF(While e q))n l c=Some out ->mapped s ->holds l s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While e q)s=Some k ->concl B c out r t k.
Proof.
induction n as[|n IH];intros l c out s r t k U M H E Nt Wk;[discriminate U|cbn[unroll]in U].
destruct(YlHO s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> & ->)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false l,addc c(YF(While e q)));split;[|split;[exact(rf_ok l s e _ H Ev)|apply Ykc4]].
destruct(gk e l)as[[]|]eqn:Gk.
+pose proof(gk_ok l s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
+injection U as<-;left;reflexivity.
+destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|];[|discriminate U];injection U as<-;left;reflexivity.
- pose proof(rf_ok l s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true l) (dec_clock s))by(exact(Ykbz _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps xs,W(rf e true l) (addc c(YF(While e q)))=Some ps/\every(fun b=>if inJ J(fst b)then Some(jexits J e)else unroll J W e(YF(While e q))n(fst b) (snd b))ps=Some xs/\forall a,List.In a xs ->List.In a out).
{ destruct(gk e l)as[[]|]eqn:Gk;[|pose proof(gk_ok l s e _ _ H Ev Gk);congruence|];(destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|]eqn:Ex;[|discriminate U];injection U as<-;exists ps,xs;split;[reflexivity|split;[exact Ex|intros a Ia;first[exact Ia|right;exact Ia]]]). }
destruct Ps as(ps&xs&Wp&Ex&Sub).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&W2& -> &Ck2)|(Rp&Ro& -> & ->)].
+apply Ykc6.
destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&La);destruct(Ykc9 _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(YI _ _ _ _ Q(M:mapped(dec_clock s)))as Mu.
refine(Ykc8 B _ oo out r t _(fun b Ib=>Sub b(Sb b Ib))_).
refine(Ykc7 B _(snd a)h h2 oo r t La _).
destruct(inJ J(fst a))eqn:Ij.
*injection Go as<-;pose proof(steady(clock u+1)u r t ltac:(lia)Mu(inJ_ok J _ _ Ha Ij)E2 Nt)as Sd.
destruct r as[[]|];cbn[concl]in Sd|-*;try exact Sd.
-- intro Z;destruct(Sd Z)as(x&X&_);discriminate X.
-- destruct Sd as(b&Ib&Hb&_);exists b;split;[exact Ib|split;[exact Hb|]].
unfold jexits in Ib;apply List.in_map_iff in Ib as(j& <- &_);exact I.
*exact(IH _ _ _ u r t h2 Go Mu Ha E2 Nt W2).
+apply Ykc6;destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
exact C.
Qed.
End Loop.
Theorem zw_ok fuel:forall p l c out s r t k,zw G J B fuel l c p=Some out ->mapped s ->holds l s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->concl B c out r t k.
Proof.
induction fuel as[|fuel IH];intros p l c out s r t k Q M H E Nt Wk;[discriminate Q|cbn[zw]in Q].
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- injection Q as<-;rewrite YaW in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;injection Wk as<-.
exists(l,addc c(YF panLang.Skip));split;[left;reflexivity|split;[exact H|apply YlHM;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p)as[ps|]eqn:Qp;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
rewrite YaW in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;exact I].
rewrite<-?YaW in Wk.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in*.
destruct(evaluate(p,set_var y v s))as[o z]eqn:Bd;injection E as<- <-.
destruct(YaD YF p(set_var y v s))as[j Jq];rewrite Jq in Wk;injection Wk as<-.
apply Ykc6.
assert(H2:holds(killx y l) (set_var y v s)).
{ apply(Ykby l s);[exact H|intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]. }
assert(H3:holds(match ef l e with Some f=>((y,None),f)::killx y l|None=>killx y l end) (set_var y v s)).
{ destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;cbn[kexp eval set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;destruct(decide _);[|congruence];injection U as<-;exact(ef_ok l s e f v H Fe Ev)]. }
pose proof(IH p _ _ _(set_var y v s)o z j Qp M H3 Bd Nt Jq)as C.
destruct o as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(a&Ia&Ha&La);exists(killx y(fst a),snd a);split;[apply List.in_map_iff;exists a;split;[reflexivity|exact Ia]|split;[|exact La]].
apply(Ykby(fst a)z);[exact Ha|intros x Dx;exact(YlHJ _ y _ x Dx)].
- destruct vk;injection Q as<-;rewrite YaW in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E; (destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I]);(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;exact I]);injection E as<- <-;injection Wk as<-; (eexists;split;[left;reflexivity|split;[|apply YlHM;first[reflexivity|apply N.add_0_r]]]);cbn[fst].
+assert(H2:holds(killx y l) (set_kvar Local y v s)).
{ apply(Ykby l s);[exact H|intros x Dx;exact(YlHL s y v x Dx)]. }
destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;change(FLOOKUP(locals(set_kvar Local y v s))y=Some u)in U;rewrite YlHK in U;injection U as<-;exact(ef_ok l s e f v H Fe Ev)].
+apply(Ykbz _ s);[reflexivity|exact H].
- injection Q as<-;rewrite YaW in Wk;cbn[work_layer]in Wk;injection Wk as<-.
assert(R:r=None \/r=Some panSem.Error).
{ clear -E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto. }
destruct R as[->| ->];[|exact I].
destruct(Ykc1 l s t d e M H E)as(_&Hs);eexists;split;[left;reflexivity|split;[exact Hs|apply YlHM;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p1)as[ps|]eqn:Q1;[|discriminate Q].
rewrite YaW in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:L1;rewrite<-?YaW in Wk;destruct(YaD YF p1 s)as[j Jq];rewrite Jq in Wk.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p1 _ _ _ s o u j Q1 M H L1 No Jq)as C.
destruct o as[o|].
+injection E as<- <-;injection Wk as Kk;assert(Xk:YF(Seq p1 p2)+(j)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply Ykc6;destruct o;cbn[concl]in C|-*;try exact C;destruct C.
+destruct(YaD YF p2 u)as[h Hw];rewrite Hw in Wk;injection Wk as Kk;assert(Xk:YF(Seq p1 p2)+(j+h)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply Ykc6.
destruct C as(a&Ia&Ha&La);destruct(Ykc9 _ _ _ Q a Ia)as(oo&Go&Sb).
refine(Ykc8 B _ oo out r t _ Sb(Ykc7 B _(snd a)j h oo r t La _)).
exact(IH p2 _ _ _ u r t h Go(YI _ _ _ _ L1 M)Ha E Nt Hw).
- rewrite YaW in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:Ev;try solve[injection E as<- <-;exact I].
rewrite<-?YaW in Wk.
pose proof(rf_ok l s e w H Ev)as Hr;pose proof(gk_ok l s e w)as Gk.
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
+destruct(YaD YF p2 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply Ykc6.
destruct(gk e l)as[[]|];[pose proof(Gk true H Ev eq_refl)as X;discriminate X|exact(IH p2 _ _ _ s r t j Q M Hr E Nt Jq)|].
destruct(zw _ _ _ _ _ _ p1)as[x|];[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|]eqn:Q2;[|discriminate Q];injection Q as<-.
exact(Ykc8 B _ z _ r t j(fun a Ia=>List.in_or_app _ _ _(or_intror Ia)) (IH p2 _ _ _ s r t j Q2 M Hr E Nt Jq)).
+destruct(YaD YF p1 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply Ykc6.
destruct(gk e l)as[[]|];[exact(IH p1 _ _ _ s r t j Q M Hr E Nt Jq)|pose proof(Gk false H Ev eq_refl)as X;discriminate X|].
destruct(zw _ _ _ _ _ _ p1)as[x|]eqn:Q1;[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|];[|discriminate Q];injection Q as<-.
exact(Ykc8 B _ x _ r t j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia)) (IH p1 _ _ _ s r t j Q1 M Hr E Nt Jq)).
- destruct(stable _ _ _)eqn:Sb;[|discriminate Q].
exact(YlHP p e(fun l0 c0=>zw G J B fuel l0 c0 p) (fun l0 c0 out0 s0 r0 t0 k0 Q0=>IH p l0 c0 out0 s0 r0 t0 k0 Q0)Sb 5%nat l c out s r t k Q M H E Nt Wk).
- assert(Kd:exists tgt,kind=Some tgt)by(destruct kind;[eauto|discriminate Q]);destruct Kd as([dst hd] & ->).
rewrite YaW in Wk;cbn[work_layer]in Wk;unfold Yhk in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(YlHN s f vs body ls rt o z j M L Bd Good Jq)as((ps&D) &Fl&Ze).
pose proof(YI _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
+assert(Wk':k=YF(panLang.Call(Some(dst,hd))f args)+j)by(destruct hd as[[? [? ?]]|];injection Wk as<-;lia);subst k;clear Wk.
destruct(negb _)eqn:Rt in E;[injection E as<- <-;exact I|].
apply negb_false_iff in Rt;apply bool_decide_spec in Rt.
destruct dst as[[[]key]|].
*destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|exact I].
rewrite D in Q.
assert(P:concl B(addc c(YF(panLang.Call(Some(Some(Local,key),hd))f args))) (posts(G f)rt key l(addc c(YF(panLang.Call(Some(Some(Local,key),hd))f args))))None(set_kvar Local key v(set_locals(locals s)z))j).
{ cbn[concl];refine(YkcA G f rt key l _ s _ v j H Rt _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;exact(YlHL(set_locals(locals s)z)key v x Dx).
- exact(YlHK(set_locals(locals s)z)key v). }
apply Ykc6;destruct hd as[[tag[err hh]]|].
-- destruct(zw _ _ _ _ _ _ hh)as[xs|];[|discriminate Q];injection Q as<-;exact(Ykc8 B _ _ _ None _ j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia))P).
-- injection Q as<-;exact P.
*discriminate Q.
*destruct hd as[|];[discriminate Q|];injection Q as<-;injection E as<- <-;apply Ykc6;eexists;split;[left;reflexivity|split;[apply(Ykbz _ s);[reflexivity|exact H]|]];cbn[snd].
destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
+destruct hd as[[tag[err hh]]|];[|injection E as<- <-;exact I].
destruct dst as[[[|]key]|];[|discriminate Q|discriminate Q];rewrite D in Q.
destruct(zw _ _ _ _ _ _ hh)as[xs|]eqn:Qh;[|discriminate Q];injection Q as<-.
destruct(bool_decide(eid=tag))eqn:Tg;[|injection E as<- <-;exact I].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection E as<- <-;exact I].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in Wk;[|injection E as<- <-;exact I].
rewrite<-?YaW in Wk.
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YaD YF hh en)as[h Hw];change(source_work YF hh en)with(source_work YF hh en)in Wk;rewrite Hw in Wk;injection Wk as<-;apply Ykc6.
refine(Ykc8 B _ xs _ r t _(fun a Ia=>List.in_or_app _ _ _(or_intror Ia))_).
refine(Ykc7 B _(addo(addc c(YF(panLang.Call(Some(Some(Local,key),Some(tag,(err,hh))))f args))) (fst(G f)))j h xs r t _ _).
*destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
*refine(IH hh _ _ _ en r t h Qh Mz _ E Nt Hw).
apply(Ykby l s);[exact H|intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- destruct(every _ _)as[ps|]eqn:Ex;[|discriminate Q];injection Q as<-.
rewrite YaW in Wk;cbn[work_layer]in Wk;unfold Yhk in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(YlHN s f vs body ls rt o z j M L Bd Good Jq)as(_&Fl&Ze).
pose proof(YI _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;exact I].
apply Bool.andb_true_iff in Sh as[S1 _];apply bool_decide_spec in S1.
lazymatch type of Wk with context[source_work _ p ?entry]=>set(en:=entry)in*end.
destruct(YaD YF p en)as[h Hw];rewrite Hw in Wk;injection Wk as<-;apply Ykc6.
destruct(evaluate(p,en))as[o2 yy]eqn:Qe;injection E as<- <-.
assert(P:exists a,List.In a(posts(G f)sh y l(addc c(YF(DecCall y sh f args p)))) /\holds(fst a)en/\Ykc2(addc c(YF(DecCall y sh f args p)))j(snd a)).
{ refine(YkcA G f sh y l _ s en v j H S1 _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct P as(a&Ia&Ha&La);destruct(Ykc9 _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(Ykc7 B _(snd a)j h oo o2 yy La(IH p _ _ _ en o2 yy h Go Mz Ha Qe Nt Hw))as C.
destruct o2 as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(b&Ib&Hb&Lb);exists(killx y(fst b),snd b);split;[apply List.in_map_iff;exists b;split;[reflexivity|exact(Sb b Ib)]|split;[|exact Lb]].
apply(Ykby(fst b)yy);[exact Hb|intros x Dx;exact(YlHJ _ y _ x Dx)].
- injection Q as<-;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;exact I.
- destruct(orb _ _)eqn:Ok;[|discriminate Q];injection Q as<-;rewrite YaW in Wk;cbn[work_layer]in Wk;injection Wk as<-;try rewrite N.add_0_r.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(_<=? _)in E;injection E as<- <-;[|exact I];cbn[concl];intro Z;apply orb_true_iff in Ok as[Ok|Ok];[destruct(rnz_ok l s e v H Ok Ev Z)|].
destruct c as[x|];[|discriminate Ok];cbn in Ok;apply N.leb_le in Ok;exists x;split;[reflexivity|exact Ok].
Qed.
End Sound.
End Q2B.
Module Qdbx.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ Qbe QsF QdIn QdZV.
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
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb9 F YF(Yh guestFn_rlp_list_count) (count_steps Yhb).
Proof.
refine(YqD F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yhb in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye0(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydp F(YaN decode_table).
Proof.
apply set_price;[exact(YWg 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydr(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb9 F YF(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydr _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YeF _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yhb,item_cost,decode_cost).
End Qdbx.
Module Q2K.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL Qfc Qo8 QbQ QJs QHK Qii QJi Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import Q0L Q0S.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qc6 QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import Qbb QT QN QaA Qa6 QuP QbY.
Import Qc6 QdW Qf5 QcL QJl QdMH Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QdP QG5 QAZ QgA QyY Qet.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu Qc6 QcL.
Import QI3 Qfg QOK QdMH.
Import QO8 Qvd Qmy Qii QnI.
Import Base.
Import QN QT QbQ QdW Qfc Qii Qf5 QnI Qmy QhL QoU QrR Qrj.
Import Lia List.
Import QdW QhL QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd QdUl Q0L Q0S Q2B.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition entry_facts(ps:list(varname*shape)):zenv:=List.map(fun p=>((fst p,None),Wd))ps.
Definition all_words(ps:list(varname*shape)):bool:=List.forallb(fun p=>match snd p with One=>true|_=>false end)ps.
Definition fully_new:N:=Eval vm_compute in Qdbx.decode_cost.
Definition YlHQ:mlstring ->spec:=let m:=fst fixed in fun f=>(if YeA f(strlit "rlp_decode_fully")then Some fully_new else YaN m f,None).
Definition put_spec f z(G:mlstring ->spec):mlstring ->spec:=fun g=>if YeA g f then(None,Some z)else G g.
Definition walked G J B f:bool:=match FLOOKUP Yi f with Some(ps,(b,_))=>andb(all_words ps) (match zw G J B 100(entry_facts ps) (Some 0)b with Some _=>true|None=>false end)|None=>false end.
Definition zstep:N:=51200000000000.
Definition zbody:N:=51200000100000.
Definition zmpt:N:=51200000200000.
Definition znode:N:=51200000300000.
Definition G1:=put_spec(strlit "_decode_step")zstep YlHQ.
Definition G2:=put_spec(strlit "_decode_witness_node_body")zbody G1.
Definition G3:=put_spec(strlit "_decode_witness_node_mpt")zmpt G2.
Definition YlHR c:key*fact:=((strlit "mode",None),K(n2w c)).
Definition YlHS:list zenv:=List.app(List.map(fun c=>[((strlit "top",None),NZ);((strlit "go",None),NZ);YlHR c]) [0;1;2]) [[((strlit "result",None),NZ);YlHR 0]].
Eval vm_compute in(YaN(fst fixed) (strlit "rlp_decode_fully"),YaN(fst fixed) (strlit "scratch_release"),YaN(fst fixed) (strlit "mpt_fail"),YaN(fst fixed) (strlit "scratch_mark")).
Lemma step_checked:walked YlHQ[]zstep(strlit "_decode_step")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlHT:walked G1 YlHS zbody(strlit "_decode_witness_node_body")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlHU:walked G2[]zmpt(strlit "_decode_witness_node_mpt")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlHV:walked G3[]znode(strlit "_decode_witness_node")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi source_work fixed zw.
Section Specs.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma YlHW ns:forall(vs:list(panSem.v 64)) (m:finite_map.fmap mlstring(panSem.v 64))x v,FLOOKUP(m|++ZIP(ns,vs))x=Some v ->List.In v vs \/FLOOKUP m x=Some v.
Proof.
induction ns as[|n ns IH];intros vs m x v Q;[destruct vs;right;exact Q|].
destruct vs as[|w vs];[right;exact Q|].
change(FLOOKUP((m|+ (n,w)) |++ZIP(ns,vs))x=Some v)in Q.
destruct(IH _ _ _ _ Q)as[I0|L];[left;right;exact I0|rewrite FLOOKUP_UPDATE in L;destruct(decide _);[injection L as ->;left;left;reflexivity|right;exact L]].
Qed.
Lemma YlHX ps(vs:list(panSem.v 64))s:locals s=FEMPTY|++ZIP(List.map fst ps,vs) ->List.Forall2(fun p v=>snd p=shape_of v)ps vs ->all_words ps=true ->holds(entry_facts ps)s.
Proof.
intros L Sh W k f v I0 E;unfold entry_facts in I0;apply List.in_map_iff in I0 as([x sh] & [= <- <-] &_).
cbn[kexp eval]in E;rewrite L in E.
destruct(YlHW _ _ _ _ _ E)as[Iv|Bad];[|rewrite FLOOKUP_EMPTY in Bad;discriminate Bad].
assert(One0:shape_of v=One).
{ clear -Sh W Iv;unfold all_words in W;induction Sh as[|p w ps vs P _ IH];[destruct Iv|].
cbn[List.forallb]in W;apply andb_true_iff in W as[W1 W2];destruct Iv as[->|Iv];[rewrite<-P;destruct(snd p);[reflexivity|discriminate W1..]|exact(IH W2 Iv)]. }
destruct v as[[w]| |];try discriminate One0;exists w;reflexivity.
Qed.
Lemma flat_ok f:@spec_ok F f(YlHQ f).
Proof.
intros ps body rt D vs s r t k M _ _ E Nt W;split;[|intros z v Q;discriminate Q].
intros n Q;unfold YlHQ in Q;cbn[fst]in Q;destruct(YdD f(strlit "rlp_decode_fully"))as[->|_].
- injection Q as<-.
assert(Dc:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Dc in D;injection D as _<- _;exact(Qdbx.decode_price F s r t k M E Nt W).
- exact(proj1(fixed_good F)f _ _ _ _ D Q s r t k M E Nt W).
Qed.
Lemma YlHY G J B f:(forall g,@spec_ok F g(G g)) ->walked G J B f=true ->@spec_ok F f(None,Some B).
Proof.
intros Gs Q ps body rt D vs s r t k M L Sh E Nt W;split;[intros n X;discriminate X|].
intros z v[= <-] ->Z;unfold walked in Q;rewrite D in Q;apply andb_true_iff in Q as[Wo Q].
destruct(zw _ _ _ _ _ _ body)as[out|]eqn:Zw;[|discriminate Q].
destruct(zw_ok G J B Gs 100%nat body _ _ _ s _ t k Zw M(YlHX ps vs s L Sh Wo)E Nt W Z)as(x& [= <-] &Le);exact Le.
Qed.
Lemma put_ok f z G:(forall g,@spec_ok F g(G g)) ->@spec_ok F f(None,Some z) ->forall g,@spec_ok F g(put_spec f z G g).
Proof. intros Gs S0 g;unfold put_spec;destruct(YdD g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g(G1 g).
Proof. exact(put_ok _ _ _ flat_ok(YlHY _ _ _ _ flat_ok step_checked)). Qed.
Lemma G2_ok:forall g,@spec_ok F g(G2 g).
Proof. exact(put_ok _ _ _ G1_ok(YlHY _ _ _ _ G1_ok YlHT)). Qed.
Lemma G3_ok:forall g,@spec_ok F g(G3 g).
Proof. exact(put_ok _ _ _ G2_ok(YlHY _ _ _ _ G2_ok YlHU)). Qed.
Theorem YlHZ:@spec_ok F(strlit "_decode_witness_node") (None,Some znode).
Proof. exact(YlHY _ _ _ _ G3_ok YlHV). Qed.
End Specs.
End Q2K.
Module Qdby.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP Qbd QbY Qab.
Import Quy QMm Qu1 Qu4 QtJ QMN QM0.
Import Qdbl QBj Qdbm QdW QDA Qf5 QcL QcX QDP QGX QJl Qdbi Qq0 Qdbn.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ Qbd FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL QfM Ql7.
Import QtJ QGY QI3 Qfg Quy QfM Qu1 Qu4 QOK QPB Qdbi Qdbo Qdbl Qdbs Qdbm.
Import Qdbn Qdbl QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN Qdbv.
Import Qdbw.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match QfM.Ybu Qdbe.hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:Yei(grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbU:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:YbU:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=Yff lean_rate T X 200 late_names(ws_row::Yff lean_rate T X 200 tab_names[Yeu pre_new;decode_row]).
Definition op_base T X P:=YgQ lean_rate T X P 200 late_names(ws_row::YgQ lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=YgQ lean_rate T X P 200 YOw(op_base T X P).
Definition op_high T X P:=YgQ lean_rate T X P 200 YFc(op_mid T X P).
Definition op_exit T X P:=YgQ lean_rate T X P 200 YNm(op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_mid T X P))paid_ranges.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:Yei mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_high T X P))split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.
Definition op_select R:=awalk lean_rate(op_rows extras)op_loops[]R 200[]Ye2.
Definition select_flat_of:=match op_select[(dispatch_name,([top],high_flat))]with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.
Definition exit_given:=List.app extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid(op_rows extras)X in awalk lean_rate T X P(op_exit T X P)200[]Ybq.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.
Lemma exit_checked:Yei exit_quote exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk op_rows op_loops Yff YgQ grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu pre_new).
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Lemma decode_holds:Ycq lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QfM.Ybu Qdbe.hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QcL.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(Qdbl.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:Ycq lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start)100%nat _[]_ s(YeG _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma paid_hold:List.Forall(Ycq lean_rate root start) (op_paid(op_rows extras)op_loops).
Proof.
unfold op_paid;apply Ynw;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply Ynw;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall(Ya9 root start)P ->List.Forall(Ybx lean_rate root start) (op_base(op_rows P)op_loops(op_paid(op_rows extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(YH1 _ _ _ _ ws_holds)|]].
apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YH1 _ _ _)Q).
Qed.
Lemma mid_hold:List.Forall(Ybx lean_rate root start) (op_mid(op_rows extras)op_loops(op_paid(op_rows extras)op_loops)).
Proof. unfold op_mid;apply YTU;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.
End Alive.
End Qdby.
Module Qdbz.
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
Import QaR Qe3 QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import Q0L Q0S.
Import words.
Import panSem.
Import panProps.
Import QT QQ QN QbY.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QAQ QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX.
Import Qbb QT QN QQ Qa6 QuP QbY.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qn9 QdNj QdMH Qq0 QdUA QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qht Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QaI.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qwv Qa3 QG8 QIE QKb Qdu QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 QtJ QI3 QNJ Qfg QOK QdMH.
Import QdUA QO8 Qvd Qii QnI Qrr.
Import Base.
Import QN QT QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW Qrr QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Qkr.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition none_called(f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb(fun g=>YeA f g)names.
Fixpoint quiet(p:prog 64):bool:=match p with|Seq a b|If _ a b=>quiet a&&quiet b|While _ a|Dec _ _ _ a=>quiet a|DecCall _ _ f _ a=>listed f&&quiet a|panLang.Call(Some(_,Some(_,(_,h))))f _=>listed f&&quiet h|panLang.Call _ f _=>listed f|panLang.Break|panLang.Continue=>true|_=>QaAE.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(callees a) (callees b) |While _ a|Dec _ _ _ a=>callees a|DecCall _ _ f _ a=>f::callees a|panLang.Call(Some(_,Some(_,(_,h))))f _=>f::callees h|panLang.Call _ f _=>[f] |_=>[]end.
Fixpoint gather n(seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with[]=>seen|f::r=>if listed seen f then gather n seen r else gather n(f::seen) (match FLOOKUP Yi f with Some(_,(b,_))=>List.app(callees b)r|None=>r end)end end.
Definition quiet_of:=gather 2000[] [strlit "_decode_witness_node"].
Definition quiet_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>negb(quiet quiet_names b)|None=>true end)quiet_names.
Eval vm_compute in(List.length quiet_names,loud).
Lemma quiet_checked:List.forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>quiet quiet_names b|None=>true end)quiet_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlHa:listed quiet_names(strlit "_decode_witness_node")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi quiet_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed quiet_names f=true ->FLOOKUP Yi f=Some(ps,(b,sh)) ->quiet quiet_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as(g&Ig&Q);destruct(YdD f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _)quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f(vs:list(panSem.v 64))b ls rt:listed quiet_names f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->quiet quiet_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as<- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaAE.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some(Exception evm_tag v),t).
Proof. intros Q M;refine(@QaAE.YDd evm_tag none_called _ F p Q s t v(proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet quiet_names p=true ->evaluate(p,s)=(Some(Exception evm_tag v),t) ->False.
Proof.
induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intro p;induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E];try solve[exact(leaf_quiet _ s t w Q M E)];cbn[quiet]in Q.
-   rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as ->_;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:R.
+injection E as ->_;exact(IHp1 _ _ _ Ck M A R).
+pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (YI _ _ _ _ R M)B E).
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(dec_clock s))with(clock s-1)in Lk.
pose proof(YI _ _ _ _ R(M:mapped(dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some(Exception evm_tag w),t) ->False)by(intro X;exact(IHn(clock u)ltac:(lia) (While e p)u t w ltac:(lia)Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)p(dec_clock s)u w(N.le_refl _)M Q R).
-   assert(Lf:listed quiet_names f=true)by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YI _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
pose proof(fun x y z=>IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))x y z M(looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k x]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+destruct o as[[d[[tag[x h]]|]]|].
*destruct(bool_decide(_=tag))eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
apply andb_true_iff in Q as[_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn(clock u)ltac:(lia)h en t w(N.le_refl _)Mu Qh E)end.
-- injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
-   apply andb_true_iff in Q as[Lf Qp];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YI _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+destruct(andb _ _)in E;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as ->_;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn[set_var set_locals clock];lia.
+injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))u _(N.le_refl _)M(looked _ _ _ _ _ Lf L)R).
Qed.
Theorem called_quiet f ps b sh s t v:listed quiet_names f=true ->FLOOKUP Yi f=Some(ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some(Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok(clock s)b s t v(N.le_refl _)M(listed_quiet _ _ _ _ L D)E). Qed.
End Sound.
End Qdbz.
Module QAb.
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
Import QaR Qe3 QaA QbY Qap QT QN QdW QhL Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ Qcg.
Import alist.
Import QiX.
Import Qq0 Qkr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list YbU.
Variable R:list YbU.
Fixpoint lwalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match(if lethal p then Some 0 else if special(YkZa::R)p then match p with|Seq a b=>if YKI a then plus(Some 1) (plus(Yzi T X l a) (option_map(fun n=>n-C) (lwalk fuel(stay a l)b)))else plus(Some 1) (plus(lwalk fuel l a) (if gone l a then Some 0 else lwalk fuel(behind a l)b)) |If e a b=>let g:=flat(range l e)in plus(Some(YF p)) (if snd g=?0 then lwalk fuel(refine e false l)b else if 1<=?fst g then lwalk fuel(refine e true l)a else match lwalk fuel(refine e true l)a,lwalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end) |Dec x _ e q=>plus(Some(YF p)) (lwalk fuel(setr x(range l e)l)q) |DecCall x sh f args q=>plus(Some(YF p)) (match Ybu R f(List.map(range l)args)with Some n=>plus(Some n) (lwalk fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (lwalk fuel(rdrop x l)q))else None end) |panLang.Call kind f args=>if negb(YkZb kind)then walk C T X P fuel l p else if Yg2 p then plus(Some(YF p)) (plus(Ybu R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>lwalk fuel[]h|_=>Some 0 end))else None|_=>Yzi T X l p end else Yzi T X l p)with Some n=>Some n|None=>Yzi T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->Yw6 root start f args out.
Hypothesis Xs:YCW root start X.
Local Abbreviation Ybx:=(QmN.Ybx C root start).
Hypothesis Ps:List.Forall(Ycq C root start)P.
Hypothesis Rs:List.Forall Ybx R.
Lemma row_live f es n vs body ls sh(s:state 64 F)l:Ybu R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->YcR C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ybu]in Q;[discriminate Q|].
destruct(YdD f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(Qfc.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_live l p n(s:state 64 F):Yzi T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YcR C s p n.
Proof. intros Q Re M H K;destruct(YPl T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(Yst C s p n Fl M H B). Qed.
Theorem lwalk_ok fuel:forall p l n(s:state 64 F),lwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YcR C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[lwalk]in Q].
lazymatch type of Q with(match ?w with Some _=>_|None=>_ end)=_=>destruct w as[m0|]eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(leaf_live l p n s Q Re M H K)]end.
destruct(lethal p)eqn:Le.
{ injection Q as<-;destruct p;try discriminate Le;apply YkZ5;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special(YkZa::R)p)eqn:Sp;[|exact(leaf_live l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_live l _ n s Q Re M H K).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YXI;intros v V Shp.
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YKI p1)eqn:Cp;apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
+destruct(lwalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YPl T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply YkZ4;[exact M|exact H|exact Fl|exact B|intros u E;exact(YkUv s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkV1 p1 l s u K E)).
+apply Ykc;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkV2 p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YkZ3;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(lwalk fuel _ p1)as[a|];[|discriminate Q];destruct(lwalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YjG C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(lwalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(lwalk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
exact(YjG C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(YkZb kind)eqn:Hk;cbn[negb]in Q;[|exact(YkZ1 C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
apply alive_call;[exact M| |exact Pure| |].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd ->;cbn[YkZb]in Hk;destruct(YdD tag evm_tag);[assumption|discriminate Hk].
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,lwalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YcR C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ybu R _ _)as[a0|]eqn:Rt.
+apply YgF in Q as(a&b& [= <-] &Qb& ->);apply Yxy;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply YgF in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(lwalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply YEE;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YGJ root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
*intros body ls rt v z En E Fr;unfold gap_of.
destruct(YdD f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
  Definition next_live fuel(a:mlstring*list rng):list YbU:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match lwalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma next_live_ok fuel a:List.Forall Ybx(next_live fuel a).
Proof.
unfold next_live;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(lwalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(lwalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_live C T X P fuel l R:list YbU:=List.fold_left(fun R a=>next_live C T X P R fuel a)l R.
Lemma fold_live_ok {F:Type} root(start:state 64 F)C T X P fuel l:(forall f args out,T f args=Some out ->Yw6 root start f args out) ->YCW root start X ->List.Forall(Ycq C root start)P ->forall R,List.Forall(Ybx C root start)R ->List.Forall(Ybx C root start) (fold_live C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as[|a l IH];intros R E;[exact E|unfold fold_live in*;cbn[List.fold_left];apply IH;exact(next_live_ok C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End QAb.
Module Qdc0.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QbQ QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import Q0L Q0S.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QAQ QaR Qb5 QbY.
Import Qc6 QJ QyV QfM.
Import QkB Qfc FrameIterationWork.
Import QCw QiX QcL.
Import words.
Import Qbb QT QN QQ Qap QaA Qa6 QuP QbY.
Import QMm QtJ.
Import Qdbl Qdbm Qc6 QdW QDA Qf5 QcL QJl Qn9 QdNj Qdbi Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qht Qet QEb.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb QkB Qdu Qc6 QcL QfM QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 QtJ QI3 QNJ Qfg QfM QOK QPB Qdbi Qdbo Qdbl Qdbm.
Import Qdbl QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qdbv Q0L Q0S Q2B.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbQ QlH QbY QaA.
Import QuM Qp5 Qjf Qe7 Qb5 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX QEu Qkr QmN Qdbv.
Import Qdbw Q2K Qdby.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition to_name:=strlit "decode_witness_to_mpt".
Definition node_name:=strlit "_decode_witness_node".
Definition to_body:=Yh guestFn_decode_witness_to_mpt.
Definition to_first:=match to_body with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition to_second:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition to_args1:=match to_body with DecCall _ _ _ a _=>a|_=>[]end.
Definition to_args2:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))=>a|_=>[]end.
Definition to_args3:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))))=>a|_=>[]end.
Definition keep_hash:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq(If _ p _)_)))))=>p|_=>panLang.Skip end.
Definition hash_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Definition after_node:=Seq(If hash_guard keep_hash panLang.Skip) (panLang.Return(Var Local(strlit "nd"))).
Definition node_bind:=DecCall(strlit "nd")One node_name to_args3 after_node.
Definition lookup_shape:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ s _ _ _))=>s|_=>One end.
Lemma to_shape:to_body=DecCall(strlit "is_empty")One(strlit "memeq")to_args1(Seq to_first(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))).
Proof. vm_compute;reflexivity. Qed.
Definition memeq_of:=match YaN(fst fixed) (strlit "memeq")with Some n=>n|None=>0 end.
Definition memeq_fee:=Eval vm_compute in memeq_of.
Definition nodedb_of:=match YaN(fst fixed) (strlit "nodedb_lookup")with Some n=>n|None=>0 end.
Definition nodedb_fee:=Eval vm_compute in nodedb_of.
Definition keep_of:=match Yzi(op_rows[])op_loops[]keep_hash with Some n=>n|None=>0 end.
Definition keep_fee:=Eval vm_compute in keep_of.
Lemma lows_checked:YaN(fst fixed) (strlit "memeq")=Some memeq_fee/\YaN(fst fixed) (strlit "nodedb_lookup")=Some nodedb_fee.
Proof. vm_cast_no_check(conj(eq_refl(Some memeq_fee)) (eq_refl(Some nodedb_fee))). Qed.
Lemma keep_checked:Yzi(op_rows[])op_loops[]keep_hash=Some keep_fee.
Proof. vm_cast_no_check(eq_refl(Some keep_fee)). Qed.
Definition small_quote p:=Yzi(op_rows[])op_loops[]p.
Lemma small_checked:(match small_quote to_first with Some n=>n<=?100|None=>false end)=true/\(match small_quote to_second with Some n=>n<=?100|None=>false end)=true.
Proof. vm_cast_no_check(conj(eq_refl true) (eq_refl true)). Qed.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+znode.
Print to_fee.
Lemma pays_enough:decode_fee+keep_fee+100<=lean_rate*32.
Proof. vm_compute;discriminate. Qed.
Lemma keep_calls:QaAE.avoids_exception evm_tag grow_calls keep_hash=true.
Proof. vm_compute;reflexivity. Qed.
Definition keep_rest:=match keep_hash with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma keep_shape:keep_hash=DecCall(strlit "h")One(strlit "alloc") [panLang.Const(n2w 32)]keep_rest.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_floor:QcL.floor_ok keep_rest=true/\QcL.floor_ok(DecCall(strlit "is_empty")One(strlit "memeq")to_args1 panLang.Skip)=true/\ QcL.floor_ok(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2 panLang.Skip)=true.
Proof. vm_compute;auto. Qed.
Lemma guard_shape:hash_guard=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Proof. reflexivity. Qed.
Definition node_body:=Yh guestFn__decode_witness_node.
Lemma node_checks:QcL.floor_ok node_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_decl:body_of(FLOOKUP Yi node_name)=node_body.
Proof. vm_compute;reflexivity. Qed.
Lemma steps_fit:YF to_body<=20/\YF(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))<=20/\YF node_bind<=20/\YF after_node<=20/\ YF(If hash_guard keep_hash panLang.Skip)<=20/\YF(panLang.Skip:prog 64)<=20/\YF(panLang.Return(Var Local(strlit "nd")):prog 64)<=20/\YF(Seq to_second node_bind)<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma sizes:keep_fee<=lean_rate/\decode_fee<=lean_rate*31/\znode+200<=lean_rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque node_body evaluate Yi source_work fixed op_rows op_loops Yzi walk known Yb8 keep_hash to_first to_second to_args1 to_args2 to_args3 lookup_shape.
Section Row.
Context {F:Type} (root:prog 64) (start:state 64 F).
Implicit Types s t u z:state 64 F.
Lemma keep_takes s t r:mapped s ->has_heap s ->evaluate(keep_hash,s)=(r,t) ->alive r=true ->r=None \/(exists v,r=Some(panSem.Return v)) \/r=Some panSem.Break \/r=Some panSem.Continue ->room t+32<=room s/\has_heap t.
Proof.
intros M H E A Kind;pose proof(QdVX.Yl7V(F:=F) (strlit "h")One(n2w 32)keep_rest(proj1 keep_floor))as T.
rewrite<-keep_shape in T.
assert(S:settles r=true)by(destruct Kind as[->|[(v& ->)|[-> | ->]]];reflexivity).
destruct(T s t r M H E S)as(X&Y);change(w2n(n2w 32:word 64)+0)with 32 in X;exact(conj X Y).
Qed.
Lemma keep_rich s:reached root start keep_hash s ->mapped s ->has_heap s ->forall r t k,evaluate(keep_hash,s)=(r,t) ->r<>Some TimeOut ->source_work YF keep_hash s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+lean_rate*room s/\has_heap t.
Proof.
intros Site M H r t k E Nt W A.
assert(Q:room t+32<=room s/\has_heap t).
{ refine(keep_takes s t r M H E A _).
destruct r as[[]|];try discriminate A;eauto.
cbn[alive]in A;destruct(YdD m evm_tag)as[->|];[|discriminate A].
destruct(@QaAE.YDd evm_tag grow_calls(@grow_calls_free)F keep_hash keep_calls s t _(proj1 M)E). }
destruct Q as(X&Y);split;[|exact Y].
pose proof(proj1(YPl(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []keep_hash keep_fee s keep_checked Site M(knows_none F s))r t k E Nt W)as B.
nia.
Qed.
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Lemma return_alive s e:has_heap s ->YcR lean_rate s(panLang.Return e) (YF(panLang.Return e:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|injection E as<- <-;discriminate A].
destruct(_<=? _)in E;injection E as<- <-;[|discriminate A];split;[change(room(empty_locals s))with(room s);lia|exact H].
Qed.
Lemma skip_alive s:has_heap s ->YcR lean_rate s panLang.Skip(YF(panLang.Skip:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[lia|exact H].
Qed.
Lemma guard_value s w:FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->eval s hash_guard=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro L;unfold hash_guard;cbn[eval];rewrite L;cbn;unfold asm.word_cmp;destruct(bool_decide(w=n2w 0))eqn:Z;cbn; (destruct(bool_decide _)eqn:Z2;first[reflexivity|exfalso;first[apply bool_decide_spec in Z|idtac];first[apply bool_decide_spec in Z2|idtac];first[congruence| (pose proof(proj2(bool_decide_spec _)Z)as X;congruence)|(pose proof(proj2(bool_decide_spec _)Z2)as X;congruence)]]).
Qed.
Lemma after_zero s:has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord(n2w 0)) ->YcR lean_rate s after_node 80.
Proof.
intros H L;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
refine(YjG lean_rate s _ _ _(Ykc lean_rate s _ _ _ _(YkZ3 lean_rate s _ _ _(YF(panLang.Skip:prog 64))_) (fun u _ Hu=>return_alive u _ Hu))_);[|lia].
intros w V;rewrite(guard_value s _ L),(proj2(bool_decide_spec _)eq_refl)in V;injection V as<-;rewrite(proj2(bool_decide_spec _)eq_refl);exact(skip_alive s H).
Qed.
Lemma seq_split s(p q:prog 64)r t k:evaluate(Seq p q,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Seq p q)s=Some k ->exists o u j,evaluate(p,s)=(o,u) /\source_work YF p s=Some j/\ (((exists o1,o=Some o1) /\r=o/\t=u/\k=1+j) \/(o=None/\exists i,evaluate(q,u)=(r,t) /\source_work YF q u=Some i/\k=1+(j+i))).
Proof.
intros E Nt W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:Ei;rewrite<-?YaW in W;destruct(YaD YF p s)as[j Jq];rewrite Jq in W.
exists o,u,j;split;[reflexivity|split;[exact Jq|]];destruct o as[o|].
- left;injection E as<- <-;split;[eexists;reflexivity|split;[reflexivity|split;[reflexivity|injection W as X;exact(eq_sym X)]]].
- right;split;[reflexivity|];destruct(YaD YF q u)as[i Iw];rewrite Iw in W;exists i;split;[exact E|split;[exact Iw|injection W as X;exact(eq_sym X)]].
Qed.
Lemma if_split s e c(p q:prog 64)r t k:eval s e=Some(ValWord c) ->c<>n2w 0 ->evaluate(If e p q,s)=(r,t) ->source_work YF(If e p q)s=Some k ->evaluate(p,s)=(r,t) /\exists h,source_work YF p s=Some h/\k=YF(If e p q)+h.
Proof.
intros V Nc E W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
rewrite<-?YaW in W;destruct(bool_decide(c=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|unfold ValWord in E,W;cbn beta iota in E,W;rewrite Z in E,W;cbn[negb]in E,W].
split;[exact E|];destruct(YaD YF p s)as[h Hw];rewrite Hw in W;exists h;split;[exact Hw|injection W as X;exact(eq_sym X)].
Qed.
  Lemma after_rich s w:reached root start after_node s ->mapped s ->has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->w<>n2w 0 ->forall r t k,evaluate(after_node,s)=(r,t) ->r<>Some TimeOut ->source_work YF after_node s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+60+lean_rate*room s/\has_heap t.
Proof.
intros Site M H L Nz r t k E Nt W A;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(Vc:exists c,eval s hash_guard=Some(ValWord c) /\c<>n2w 0).
{ eexists;split;[rewrite(guard_value s w L),Z;reflexivity|intro X;apply(f_equal w2n)in X;vm_compute in X;discriminate X]. }
destruct Vc as(c&V&Nc).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ s)) (branch_run _ _ _ s _ V))as Kr;destruct(bool_decide(c=n2w 0))eqn:Z1 in Kr;[apply bool_decide_spec in Z1;contradiction|cbn[negb]in Kr].
destruct(seq_split s _ _ r t k E Nt W)as(o&u&j&Ei&Jq&Rest).
destruct(if_split s _ c _ _ o u j V Nc Ei Jq)as(Ek&h&Hw&Qj).
destruct Rest as[(_& -> & -> &Qk)|(-> &i&Eq&Iw&Qk)].
- destruct(keep_rich s Kr M H o u h Ek Nt Hw A)as(X&Y);split;[lia|exact Y].
- destruct(keep_rich s Kr M H None u h Ek ltac:(discriminate)Hw eq_refl)as(X&Y).
destruct(return_alive u _ Y r t i Eq Nt Iw A)as(X1&Y1);split;[lia|exact Y1].
Qed.
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->YcR lean_rate s node_bind(znode+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_&_&S1&_);pose proof sizes as(K1&K2&K3).
unfold node_bind in E,W,S1,Site;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s node_name to_args3 body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
pose proof L as L0;rewrite(proj1 M)in L0;unfold lookup_code in L0.
destruct(FLOOKUP Yi node_name)as[[ps[b sh]]|]eqn:D;[|discriminate L0];destruct(andb _ _)eqn:Cc in L0;[|discriminate L0];injection L0 as Eb El Er.
apply andb_true_iff in Cc as[_ Shs];apply bool_decide_spec in Shs.
assert(Nb:body=node_body)by(rewrite<-Eb;transitivity(body_of(FLOOKUP Yi node_name));[rewrite D;reflexivity|exact node_decl]).
assert(Dear:YcR lean_rate(set_locals ls(dec_clock s))body decode_fee).
{ pose proof(YH1 _ _ _ _(decode_holds root start Hot))as Ra;unfold decode_row in Ra;cbn[fst snd]in Ra.
subst b;refine(YkZ1 _ _ _ _(Qdbl.hot_rate_lift root start body decode_fee _ _(set_locals ls(dec_clock s))_ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some(panSem.Return v) ->zeroish v ->j<=znode).
{ intros v ->Zv;subst b.
refine(proj2(YlHZ ps body sh D vs(set_locals ls(dec_clock s))_ z j M(eq_sym El)_ Bd Good J)znode v eq_refl eq_refl Zv).
clear -Shs;induction Shs;constructor;assumption. }
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;discriminate A].
- destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[Q1 Q2];apply bool_decide_spec in Q1;apply bool_decide_spec in Q2.
destruct(Dear _ _ _ Bd Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Rz:room z<=room s).
{ refine(proj1(QcL.YeC body(set_locals ls(dec_clock s))z _ _ M H Bd eq_refl));rewrite Nb;exact(node_checks). }
lazymatch type of W with context[source_work _ after_node ?entry] =>set(en:=entry)in*end.
destruct(YaD YF after_node en)as[h Hw];rewrite Hw in W.
destruct(evaluate(after_node,en))as[o2 y]eqn:Qe;injection E as<- <-.
assert(Rn:reached root start after_node en)by(refine(reached_child _ _ _ _ _ _ Site _);eapply continuation_run;eassumption).
assert(Qk:YF(DecCall(strlit "nd")One node_name to_args3 after_node)+(j+h)=k)by(injection W as X0;exact X0).
destruct v as[[w]| |];try discriminate Q1.
assert(Ln:FLOOKUP(locals en) (strlit "nd")=Some(ValWord w))by(exact(YlHK(set_locals(locals s)z) (strlit "nd") (ValWord w))).
change(room en)with(room z)in*.
lazymatch goal with|-_+_*room ?w<=_/\_=>change(room w)with(room y)end.
destruct(classic(w=n2w 0))as[->|Nz].
+pose proof(Cheap _ eq_refl(or_introl eq_refl))as Cj;destruct(after_zero en Y Ln o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 Cj X2 Rz;nia|exact Y2].
+destruct(after_rich en w Rn Mz Y Ln Nz o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 X X2 K1 K2;nia|exact Y2].
- exfalso;injection E as<- <-;cbn[alive]in A;destruct(YdD eid evm_tag)as[->|];[|discriminate A].
subst b;exact(Qdbz.called_quiet _ _ _ _ _ z exn Qdbz.YlHa D(M:mapped(set_locals ls(dec_clock s)))Bd).
Qed.
Lemma small_alive s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->YcR lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|]eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(YPl(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []p n s Sq Re M(knows_none F s))as(B&Fl).
exact(YjG lean_rate s p _ _(Yst lean_rate s p n Fl M H B)Q).
Qed.
Lemma low_call s f args body ls rt n:YaN(fst fixed)f=Some n ->mapped s ->QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body n.
Proof.
intros Q M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _);[|discriminate L];injection L as<- <- <-.
exact(proj1(fixed_good F)f _ _ _ _ D Q(set_locals _(dec_clock s))r t k M E Nt W).
Qed.
Theorem decode_alive:Ybx lean_rate root start(to_name,([top;top],to_fee)).
Proof.
intros ps body sh D s vs Site M H _ _ _;cbn[fst snd]in*.
assert(Eb:body=to_body)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
pose proof steps_fit as(S0&S1&_&_&_&_&_&S2);rewrite to_shape in Site,S0|-*.
refine(YjG lean_rate s _ _ _(YEE lean_rate 0 s _ _ _ _ _ memeq_fee(1+(100+(20+(nodedb_fee+(1+(100+(znode+100)))-lean_rate*0))))M H(fun body ls rt En=>low_call s _ _ body ls rt _(proj1 lows_checked)M En) (proj1(proj2 keep_floor))_ _)_).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(Ykc lean_rate en _ _ _ _(small_alive en to_first(proj1 small_checked) (reached_child _ _ _ _ _ _ Ren(seq_left_run _ _ en))Me He)_).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren(seq_right_run _ _ en u Eu))as Ru;pose proof(YI _ _ _ _ Eu Me)as Mu.
refine(YjG lean_rate u _ _ _(YEE lean_rate 0 u _ _ _ _ _ nodedb_fee(1+(100+(znode+100)))Mu Hu(fun body ls rt En=>low_call u _ _ body ls rt _(proj2 lows_checked)Mu En) (proj2(proj2 keep_floor))_ _)_).
+intros;lia.
+intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(Ykc lean_rate e2 _ _ _ _(small_alive e2 to_second(proj2 small_checked) (reached_child _ _ _ _ _ _ R2(seq_left_run _ _ e2))M2 H2)_).
intros u2 E2 Hu2;exact(node_alive u2(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ e2 u2 E2)) (YI _ _ _ _ E2 M2)Hu2).
+clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+znode<=to_fee)by(vm_compute;discriminate);lia.
Qed.
End Row.
End Qdc0.
Module Qdc1.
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
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ Qfy QdW QhL Qmz QsF QdIn.
Import IRBackCapDecoderItems QPl QwQ Qab Qmb QdIq.
Import QdZS QdZT.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTp.
Import Qad QaP Q87 QyZ Qp9 QbTL QAd.
  Definition YlHb:N:=(2952790016-2701131776)/56.
Definition YlHc(m:Yxe)kinds live:Prop:=holds(Yk8 kinds live)m/\ (forall n,live n ->w2n n+YcX(kinds n)<=w2n Yy) /\ (forall a b,live a ->live b ->a<>b ->w2n a+YcX(kinds a)<=w2n b \/w2n b+YcX(kinds b)<=w2n a).
Lemma YlHd:ordinaryDomain(n2w 0) ->False.
Proof. intro D;pose proof(proj1(YCt _ D))as A;vm_compute in A;apply A;reflexivity. Qed.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(Q87.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(Q87.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(Yk8 kinds live)(memory s).
Hypothesis Key:Yyx s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+YcX(kinds x)<=w2n Yy.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+YcX(kinds a)<=w2n b \/w2n b+YcX(kinds b)<=w2n a.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YXx YAl).
Lemma graph_step pos node f r t k:w2n pos<=L ->YfG live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YF loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\YfG live node' /\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YF loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YOJ+4+h/\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YF loop)with 4 in*.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YF loop)with 4 in W.
destruct(eval st YXx)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YAl,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaD YF YAl(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(Q87.placed_env F s pos node nibs n E).
destruct(YlE8 F _ _ W0 pos node nibs n res j M' (YEC F s)E' Le B nt J)as[Cap Next].
rewrite<-YaW,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIT YaIG YAl eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[YkU]in W;destruct(YaD YF loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIN YOQ YAl eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,Q87.placed,YM5;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YOQ(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yan YXx u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaW in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YR5)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIR;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YR5(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold Q87.placed;rewrite<-YaIP;apply YaIQ;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIK x(dec_clock st)u N0 P0 B).
unfold st,Q87.placed,YM5;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:YfG live node').
{ assert(Cu:YgEr(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,Q87.placed,YM5;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split; [exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgF3(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x&y&Nx&Lx&_).
unfold Ya in Nx;change(strlit "node")with YR5 in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition still(x:word 64*word 64):Prop:=w2n(snd x)<=L/\ordinaryDomain(fst x) /\live(fst x) /\kinds(fst x)=extension_block.
Definition YlHe(x:word 64*word 64):N:=(w2n(fst x)-2701131776)/56*(L+1)+w2n(snd x).
Lemma YlHf x:still x ->YlHe x<YlHb*(L+1).
Proof.
destruct x as[a p];intros(Lp&D&Lv&K);unfold YlHe;cbn[fst snd]in*.
pose proof(proj1(YCt _ D))as Low;pose proof(Below a Lv)as High;rewrite K in High;cbn[YcX]in High.
change(2701131776<=w2n a)in Low;change(w2n a+56<=2952790016)in High.
assert(Q:(w2n a-2701131776)/56+1<=YlHb).
{ unfold YlHb;replace((w2n a-2701131776)/56+1)with((w2n a-2701131776+1*56)/56)by(rewrite N.div_add by discriminate;reflexivity);apply N.div_le_mono;[discriminate|lia]. }
clear -Lp Q;revert Lp Q;generalize((w2n a-2701131776)/56)YlHb L(w2n p);intros u v l q;nia.
Qed.
Lemma YlHg x y:x+56<=y ->x/56<y/56.
Proof. intro H;apply N.lt_le_trans with((x+1*56)/56);[rewrite N.div_add by discriminate;lia|apply N.div_le_mono;[discriminate|lia]]. Qed.
Lemma YlHh x y:still x ->still y ->YlHe x=YlHe y ->x=y.
Proof.
destruct x as[a p],y as[b q];intros(Lp&D&Lv&K) (Lq&D' &Lv' &K')Eq;unfold YlHe in Eq;cbn[fst snd]in*.
pose proof(proj1(YCt _ D))as Low;pose proof(proj1(YCt _ D'))as Low';change(2701131776<=w2n a)in Low;change(2701131776<=w2n b)in Low'.
assert(Both:(w2n a-2701131776)/56=(w2n b-2701131776)/56/\w2n p=w2n q).
{ clear -Lp Lq Eq;revert Lp Lq Eq;generalize((w2n a-2701131776)/56) ((w2n b-2701131776)/56)L(w2n p) (w2n q);intros u v l x y;intros;assert(u=v)by nia;subst;lia. }
destruct Both as[Qa Qp];assert(p=q)as ->by(rewrite<-(n2w_w2n p),<-(n2w_w2n q),Qp;reflexivity).
destruct(classic(a=b))as[->|N0];[reflexivity|exfalso].
destruct(Apart a b Lv Lv' N0)as[H|H];rewrite ?K,?K' in H;cbn[YcX]in H.
- pose proof(YlHg(w2n a-2701131776) (w2n b-2701131776)ltac:(lia));lia.
- pose proof(YlHg(w2n b-2701131776) (w2n a-2701131776)ltac:(lia));lia.
Qed.
Lemma YlHi path:List.NoDup path ->(forall x,List.In x path ->still x) ->N.of_nat(List.length path)<=YlHb*(L+1).
Proof.
intros U St;set(all:=List.map N.of_nat(List.seq 0(N.to_nat(YlHb*(L+1))))).
assert(Len:List.length all=N.to_nat(YlHb*(L+1)))by(unfold all;rewrite List.length_map,List.length_seq;reflexivity).
assert(Nd:List.NoDup(List.map YlHe path)).
{ clear Len all;induction U as[|x l Out U IH];[constructor|cbn[List.map];constructor].
- intro I;apply List.in_map_iff in I as(y&Eq&Iy);apply Out;rewrite<-(YlHh y x(St y(or_intror Iy)) (St x(or_introl eq_refl))Eq);exact Iy.
- apply IH;intros y I;apply St;right;exact I. }
pose proof(List.NoDup_incl_length Nd(l':=all))as Le;rewrite List.length_map,Len in Le.
assert(Inc:List.incl(List.map YlHe path)all).
{ intros c I;apply List.in_map_iff in I as(x& <- &Ix);pose proof(YlHf x(St x Ix))as B.
apply List.in_map_iff;exists(N.to_nat(YlHe x));split;[apply N2Nat.id|apply List.in_seq;lia]. }
specialize(Le Inc);lia.
Qed.
Definition graph_total:N:=2*(8+P)+1000*L+(YOJ+4)*(YlHb*(L+1)).
Theorem graph_loop_work pos node f r t k:w2n pos<=L ->YfG live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YF loop(set_clock f(placed s pos node))=Some k ->k<=graph_total.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YF loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L/\YfG live(fst x))still(2*(8+P)+1000*L) (YOJ+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold ProofBatch0163.QdZT.YlE9 in*;cbn[fst snd]in*.
destruct(graph_step ps nd g o v h Fits Lv Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lv' &Lt&Run' &W' &Pay)];[left;lia|].
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[|lia]].
split;[exact Fits|cbn[fst];split;[exact D0|]].
destruct T as(_&_&_&Tag&_);destruct Lv as[->|Lv];[exfalso;exact(YlHd D0)|split;[exact Lv|]].
destruct(Graph nd Lv)as(Tg&_);unfold Ygo,Q87.W0 in Tag;cbn[wm]in Tag.
assert(Same:YmH(kinds nd)=n2w 2)by(rewrite<-Tg;exact Tag);destruct(kinds nd);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)].
- pose proof(YlHi path Un St)as Third;cbn[snd]in Cost;unfold graph_total.
assert((YOJ+4)*N.of_nat(List.length path)<=(YOJ+4)*(YlHb*(L+1)))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
Definition graph_price(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YOJ+4)*(YlHb*(L+1))).
Theorem graph_walk_work(s:state 64 F)nb n L kinds live root:YlHc(memory s)kinds live ->YfG live root ->Ya s(strlit "node")root ->Yyx s nb(w2n n) ->mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->Qb5.Ybr s(Yh guestFn_trie_walk) (graph_price L).
Proof.
intros(Graph&Below&Apart)Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YOQ One(panLang.Const(n2w 0)) (Seq(While YXx YAl) (panLang.Return YaIW)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YOJ+4)*(YlHb*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YOJ+4)*(YlHb*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold graph_price;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YOJ+4)*(YlHb*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIW))).
eapply YpU;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIX;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YOQ(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(YdD x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(YdD x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YR5=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold Q87.placed;rewrite<-YaIP;apply YaIQ;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(graph_loop_work st nb n kinds live M Env Fx Graph Key Below Apart(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition graph_64:N:=Eval vm_compute in graph_price 64.
Print graph_64.
End Qdc1.
Module QQz.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QQ QdW QhL QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qad QaP Q87 QyZ Qp9 QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qcm QcR Qbb.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Rules.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma flat_seq s p q a b:work s p a ->(forall u,evaluate(p,s)=(None,u) ->work u q b) ->work s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J).
pose proof(Q u eq_refl _ _ _ E Nt Hw).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma flat_bind s key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma flat_call s kind f args a:kind=None \/kind=Some(None,None) -> (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->work s(panLang.Call kind f args) (YF(panLang.Call kind f args)+a).
Proof.
intros Kd P r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ B Good J)as X.
destruct Kd as[->| ->];destruct o as[res|];try destruct res;cbn beta iota in W;injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+a)end;lia.
Qed.
  Lemma YlHj f(Sp:spec)s args body ls rt n:@QdW.spec_ok F f Sp ->mapped s ->QJ.entry_call s f args body ls rt -> (forall vs w,extra.OPT_MMAP(eval s)args=Some vs ->Sp vs w(fun k=>k<=n) (fun _ _ k=>k<=n)) ->work(set_locals ls(dec_clock s))body n.
Proof.
intros Ok M(vs&Args&L&_)Pre r t k E Nt W.
rewrite(proj1 M)in L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool eqn:Q in L;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Q as[_ Q];apply bool_decide_spec in Q.
assert(Sh:List.map snd ps=List.map(shape_of(a:=64))vs)by(clear -Q;induction Q as[|p v ps vs H Q IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]]).
pose proof(Ok _ _ _ D _ _ vs _ _(M:mapped(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s))) (YEC F _)eq_refl Sh(Pre vs _ Args)r t k E Nt W)as H.
destruct r as[[]|];try exact H;destruct H as(w' &_&H);exact H.
Qed.
Lemma YlHk f s args body ls rt n:@QdW.spec_ok F f(Yfq n) ->mapped s ->QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body n.
Proof. intros Ok M En;apply(YlHj f _ s args body ls rt n Ok M En);intros vs w _;split;[intros k H;exact H|intros _ _ k H _;exact H]. Qed.
End Rules.
Import Qan Qaa.
Open Scope N_scope.
  Definition slab_forest {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaF=Some(ValWord nib) /\ Yb5 s Yc2 Yc1 YG/\ memory s(ws+n2w 24)%w=Word child/\holds(Yk8 kinds live)(memory s) /\ (YfG live child/\(forall n,live n ->w2n ws+40<=w2n n/\w2n n+YcX(kinds n)<=w2n top) /\ (forall a b,live a ->live b ->a<>b ->w2n a+YcX(kinds a)<=w2n b \/w2n b+YcX(kinds b)<=w2n a) /\ w2n ws+40<=w2n top/\w2n top<=w2n Yy/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws).
Definition Ymp:list mlstring:=[strlit "ws";YaF;strlit "keccak_st";strlit "keccak_pad"].
Lemma YlHl kinds live top a(n:word 64):live n ->w2n n+YcX(kinds n)<=w2n(top:word 64) -> (a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=QwY.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n top.
Proof.
intros Lv Fit At;pose proof(w2n_lt top)as T;destruct At as[->|Field].
- destruct(kinds n);cbn[YcX]in Fit;lia.
- destruct(kinds n);cbn[YcX]in Fit;try contradiction.
+subst a;rewrite Yo by lia;lia.
+destruct Field as(i&Small& ->);unfold QwY.slot_address;rewrite Yo by lia;lia.
Qed.
Lemma slab_move {F}(s t:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live -> (forall key,List.In key Ymp ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->slab_forest t ws top child nib kinds live.
Proof.
intros(W&N& (K1&K2&K) &C&G&R)Gl Me.
pose proof R as(_&Fit&_&Room&_);pose proof(w2n_lt top)as T.
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yo by lia;lia|rewrite Yo by lia;lia]|split;[|exact R]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(Lo&Hi);destruct(YlHl kinds live top a n Lv Hi At)as(X&Y);apply Me;lia.
Qed.
Lemma slab_graph {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlHc(memory s)kinds live.
Proof.
intros(_&_&_&_&G&_&Fit&Apart&_&Lim&_);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
End QQz.
Module Qdc2.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QhL QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QhL QaY QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QKp QdIq.
Import Qaj Qam Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qae QcR QaKQ Qbb QYn.
Import Qad QbIX QDn QYn QaY Qbb QaKQ QAd Q87 Qdc1 QdZU QQz Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Local Abbreviation kept:=(@QaY.discard).
Lemma work_most(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma flat_return(s:state 64 F)e:work s(panLang.Return e) (YF(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl. Qed.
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
Definition look_price:N:=Eval vm_compute in YlEG+graph_64+100.
Theorem look_forest_work(e:state 64 F)ws top child nib kinds live key:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb look_price.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lim&Fr&Nw).
pose proof(w2n_lt ws)as Tw.
refine(work_most e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(YlHj(strlit "key_to_nibbles")_ e _ body ls rt YlEG(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaF)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as<-;cbn[YlEH].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaF);rewrite N0;reflexivity. }
destruct(QiQ.call_none _ _ _ _ Eu)as(b&ls&rt&v&z&En&Run&Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)nibs_known Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YaGP e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz&Mz).
pose proof(YcDY e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:Yyx u nib 64).
{ rewrite Back;exact Pz. }
pose proof(slab_move e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaF);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)steps_known Args2 En2)as(-> & ->).
match goal with|- Qb5.Ybr ?x _ _=>set(e2:=x)end.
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
{ intros body ls rt En;exact(YlHk(strlit "heap_mark")e _ body ls rt 100(YhwT F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_&Mg);destruct(globals_step e z Mg)as(Mz&Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YI _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YlHk(strlit "alloc")s1 _ b1 l1 r1 100(YPY F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)alloc_known eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdU e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p&Hp1&Grow&Q1& -> &Mz1&Gz1).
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
refine(YlHj(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as<-;unfold priced;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ YlEL)). }
intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M2).
pose proof(YfO9 s2 u _ _(proj1 M2)Eu)as Gu.
destruct(QiQ.call_none _ _ _ _ Eu)as(_&_&_&_&zu&_&_&Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2&_& (Ks&Kp&Als&Alp&Sp1&Sp2) &_).
assert(Fu:slab_forest u ws top child nib kinds live).
{ refine(slab_move s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(Ybmq s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);pose proof(w2n_lt Yy);lia. }
pose proof Fu as(Wu&_&_&Cu&_).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4&Av&_);cbn[extra.OPT_MMAP]in Av|- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(loaded_field u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)look_known Args4 En4)as(-> & ->).
match goal with|- Qb5.Ybr ?x _ _=>set(e4:=x)end.
refine(look_forest_work e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YI _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YlHk(strlit "heap_release")s5 _ b5 l5 r5 100(YhwU F)M5 En5). }
intros u5 _;apply flat_return. }
vm_compute;discriminate.
Qed.
End Leaf.
Print look_price. Print leaf_price.
End Qdc2.
Module Qdc3.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL Qmb QsF QdIn QdZV Qdbx QQz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi source_work affine_prices.
  Definition item_slice(n:N):N:=1000+count_steps n.
Definition YlHm(n:N):N:=item_slice n+1000.
Lemma YlHn p n:p<wrap ->n<=wrap ->Ykt p 0 n<=n.
Proof. intros;span_facts;lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. intro H;unfold count_steps;apply N.add_le_mono_l,N.mul_le_mono_l;exact H. Qed.
Lemma YlHo(p len n:word 64)k:w2n n<=w2n len ->k<=count_steps(Ykt(w2n p)0(w2n n)) ->k<=count_steps(w2n len).
Proof.
intros Le K;refine(N.le_trans _ _ _ K(count_mono _ _(N.le_trans _ _ _(YlHn _ _(Ykd p) (N.lt_le_incl _ _(Ykd n)))Le))).
Qed.
Lemma YlHp(len n:word 64):len<>n2w 0 ->w2n n<=w2n(len-n2w 1)%w ->w2n n<=w2n len.
Proof.
intros Nz Le;assert(P:0<w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
rewrite(QEM.one_less len P)in Le;lia.
Qed.
Lemma YlHq(a b:word 64):(if asm.word_cmp Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;tests;numbers;lia. Qed.
Lemma YlHr(a b:word 64):(if asm.word_cmp Equal a b then n2w 1 else n2w 0:word 64)=n2w 0 ->a<>b.
Proof. intros H E;subst;tests;numbers;congruence. Qed.
Lemma YlHs(a b n:word 64):w2n b<=w2n a ->w2n n<=w2n(a-b)%w ->w2n n<=w2n a.
Proof. intros Le H;rewrite(QsF.sub_value a b Le)in H;lia. Qed.
Ltac shorten:=match goal with E:(if asm.word_cmp Equal ?l(n2w 0)then _ else _)=n2w 0,K:?k<=count_steps(Ykt _ 0(w2n ?n)) |- _=>apply YlHr in E;assert(k<=count_steps(w2n l))by(refine(YlHo _ l n k _ K);apply(YlHp l n E);repeat match goal with G:(if asm.word_cmp Lower _ _ then _ else _)=n2w 0|- _=>apply YlHq in G end;first[assumption|eapply YlHs;eassumption])end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Section Slices.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_lookup:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  End Slices.
Definition YlHt:N:=Eval vm_compute in YlHm(2952790016-2701132496).
Print YlHt.
End Qdc3.
Module Qdc4.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QaA QbY QT QN QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ Qp9 QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc2 Qdc3 Qau.
    Definition YdpX(live:word 64->Prop)(v:word 64):Prop:=YfG live(v-n2w 1)%w.
    Section Read.
Context {F:Type}.
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Local Abbreviation work:=(@Qb5.Ybr F).
    End Read.
End Qdc4.
Module Qdc5.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QdW QBL Qi8 QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc2 Qdc3 Qau Qdc4 QbJ.
  Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Definition storage_tail:prog 64:=ltac:(let b:=eval cbv[Yh guestFn_ws_get_storage body]in(Yh guestFn_ws_get_storage)in match b with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ ?t)))=>exact t end).
Section Tail.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma flat_if s g p q a:(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work s p a) ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0 ->work s q a) ->work s(If g p q) (YF(If g p q)+a).
Proof.
intros P Q r t k E good W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:G;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct v as[[w]|x|x y];try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-?YaW in W.
- apply bool_decide_spec in Z;destruct(YaD YF q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q w eq_refl Z _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
- assert(Nz:w<>n2w 0)by(intros ->;rewrite bool_decide_eq_true_2 in Z by reflexivity;discriminate Z).
destruct(YaD YF p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl Nz _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
Qed.
Lemma YlHu s:work s panLang.Skip 1.
Proof. intros r t k _ _ W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. Qed.
  Lemma guard_off s u g q:(forall t,evaluate(q,s)<>(None,t)) ->evaluate(If g q panLang.Skip,s)=(None,u) ->u=s/\exists w,eval s g=Some(ValWord w) /\w=n2w 0.
Proof.
intros Out;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[v|];[|intros B;discriminate B].
destruct v as[[w]|x|x y];try(intros B;discriminate B);destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- rewrite evaluate_eqn;cbn[evaluate_body];intros B;injection B as<-;split;[reflexivity|exists w;split;[reflexivity|apply bool_decide_spec in Z;exact Z]].
- intro B;exfalso;exact(Out u B).
Qed.
Definition YlHv:N:=Eval vm_compute in sharp_steps 32.
Definition tail_price:N:=Eval vm_compute in look_price+YlHv+YlHt+10000.
End Tail.
Print tail_price.
End Qdc5.
Module Qdc6.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc2 Qdc3 Qau Qdc4 QbJ.
  Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Import Qdc5.
  Definition walkb0:prog 64:=Yh guestFn_trie_walk.
Definition YlHw:prog 64:=match walkb0 with Dec _ _ _(Seq w _)=>w|_=>panLang.Skip end.
Definition YlHx:prog 64:=match YlHw with While _ b=>b|_=>panLang.Skip end.
Definition no_leaf:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Local Opaque evaluate Yi guestAst source_work YlHx.
Local Abbreviation lookz:=(Yh guestFn_trie_lookup).
Lemma YNp {F} (s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->@Qb5.Ybr F(set_var key v s)q n) -> @Qb5.Ybr F s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
rewrite<-?YaW in W;change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(bool_decide _)eqn:Bs;cbn beta iota in W;[|injection W as<-;lia].
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J);lia.
Qed.
Definition YlHy:N:=Eval vm_compute in YlEG+300.
Definition YlHz:N:=Eval vm_compute in YlHy+YlHv+10000.
Print YlHz.
End Qdc6.
Module Qdc7.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbe QbQ QdW Qfc Qxb Qii Qf5 QnI Qln Qny QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QkX QdW Qbe QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QbQ Qbe QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc2 Qdc3 Qau Qdc4 QbJ Qdc5 Qdc6 QkX QlH.
  Local Abbreviation work:=(@Qb5.Ybr _).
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
Lemma YlI0 {F} (s u:state 64 F)x e:evaluate(Assign Local x e,s)=(None,u) ->exists v,eval s e=Some v/\u=set_var x v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-;exists v;split;reflexivity|discriminate E].
Qed.
Lemma skip_none {F} (s u:state 64 F):evaluate(panLang.Skip,s)=(None,u) ->u=s.
Proof. intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;congruence. Qed.
Lemma YlI1 {F} (s:state 64 F)p n:mapped s ->(match Ydr Yvu p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q r t k E Nt W;destruct(Ydr Yvu p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
exact(N.le_trans _ _ _(YeF _ Yzf _ _ P s _ _ _ M E Nt W)Q).
Qed.
Lemma keep {F} (s:state 64 F)x y v w:x<>y ->Ya s x w ->Ya(set_var y v s)x w.
Proof. intros N H;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[congruence|exact H]. Qed.
Lemma put {F} (s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Q];[reflexivity|congruence]. Qed.
Lemma YlI2:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlI3:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_scan base rate n b:n<=b ->QkX.scan_steps base rate n<=base+rate*(b/8+7).
Proof.
intro L;unfold QkX.scan_steps;pose proof(N.Div0.div_le_mono n b 8 L);pose proof(N.mod_lt n 8 ltac:(discriminate)).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma copy_at {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va&vb&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlI2 A2 En)as(-> & ->).
refine(work_most _ _ _ _(Yhve _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Lemma zero_at {F} (s:state 64 F)a c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memzero") [a;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va,extra.OPT_MMAP(eval s) [a;c]=Some[va;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlI3 A2 En)as(-> & ->).
refine(work_most _ _ _ _(Yhvf _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 36 65 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
  Definition YlI4:exp 64:=Cmp Lower(Var Local(strlit "start")) (Var Local(strlit "buf_len")).
Definition YlI5:prog 64:=Assign Local(strlit "avail") (Op Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition YlI6:prog 64:=If(Cmp Lower(Var Local(strlit "size")) (Var Local(strlit "avail"))) (Assign Local(strlit "avail") (Var Local(strlit "size")))panLang.Skip.
Definition YlI7:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "out");Op Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition YlI8:prog 64:=panLang.Call(Some(None,None)) (strlit "memzero") [Op Add[Var Local(strlit "out");Var Local(strlit "avail")];Op Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Lemma read_shape:readb=Dec(strlit "avail")One(panLang.Const(n2w 0)) (Seq(If YlI4(Seq YlI5(Seq YlI6 YlI7))panLang.Skip) (Seq YlI8(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlI9 {F} (s u:state 64 F)sz a:Ya s(strlit "size")sz ->Ya s(strlit "avail")a ->evaluate(YlI6,s)=(None,u) ->Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz.
Proof.
intros Sz Av E;destruct(if_none _ _ _ _ _ E)as(w&G&E2).
assert(G2:w=if word_lo sz a then n2w 1 else n2w 0).
{ cbn[eval lookup_kvar]in G;unfold Ya in Sz,Av;rewrite Sz,Av in G;cbn[ValWord word_cmp]in G;destruct(word_lo sz a);injection G as<-;reflexivity. }
rewrite word_lo_w2n in G2;destruct(w2n sz<?w2n a)eqn:C;subst w.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E2;cbn iota in E2.
destruct(YlI0 _ _ _ _ E2)as(v&V& ->);cbn[eval lookup_kvar]in V;unfold Ya in Sz;rewrite Sz in V;injection V as<-.
split;[apply keep;[discriminate|exact Sz]|exists sz;split;[apply put|apply N.le_refl]].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E2;cbn iota in E2;rewrite(skip_none _ _ E2).
split;[exact Sz|exists a;split;[exact Av|apply N.ltb_ge in C;exact C]].
Qed.
Lemma YlIA {F} (s u:state 64 F)f args x w:evaluate(panLang.Call(Some(None,None))f args,s)=(None,u) ->Ya s x w ->Ya u x w.
Proof. intros E H;destruct(QiQ.call_none _ _ _ _ E)as(_&_&_&_&y&_&_&Back);unfold Ya;rewrite Back;exact H. Qed.
Lemma YlIB {F} (s u:state 64 F):evaluate(YlI5,s)=(None,u) ->exists a,u=set_var(strlit "avail") (ValWord a)s.
Proof.
intro E;destruct(YlI0 _ _ _ _ E)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V.
cbn[lookup_kvar]in V;destruct(FLOOKUP(locals s)(strlit "buf_len"))as[[[a]| |]|],(FLOOKUP(locals s)(strlit "start"))as[[[b]| |]|];try discriminate V;cbn in V;injection V as<-;eexists;reflexivity.
Qed.
Definition short_read:N:=Eval vm_compute in 2000+(38+96*(32/8+7))+(36+65*(32/8+7)).
Theorem YlIC {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=32 ->work s readb short_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(work_most s _ _ _(YNp s _ _ _ _(1+((300+(38+96*(32/8+7)))+(1+((200+(36+65*(32/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(work_most s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(32/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(work_most s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(32/8+7))) (YlI1 s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YI _ _ _ _ Em M1)as Mm;destruct(YlIB _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(work_most m _ _ _(flat_seq m _ _ 50(30+(38+96*(32/8+7))) (YlI1 m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu Mm)as Mu;destruct(YlI9 _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(work_most u _ _ _(flat_call u _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 32 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(work_most _ _ _ _(YlHu _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YI _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlIB _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlI9 _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlIA _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlIA _ _ _ _ _ _ E6 A2)|exact L2]].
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
  Definition YlID k:exp 64:=panLang.Load panLang.One(Op Add[Var Global(strlit "ev");panLang.Const(n2w k)]).
Definition YlIE:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "ns");YlID 8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YlIF:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq(If _ g _)_))=>g|_=>panLang.Skip end.
Definition YlIG:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition push_full:prog 64:=match YlIF with Seq a _=>a|_=>panLang.Skip end.
Definition YlIH:prog 64:=match YlIF with Seq _(Dec _ _ _(Seq a _))=>a|_=>panLang.Skip end.
Definition YlII:prog 64:=match YlIF with Seq _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YlIJ:exp 64:=Cmp NotLower(Var Local(strlit "sp")) (Var Local(strlit "cap")).
Lemma push_shape:pushb=Dec(strlit "sp")One(YlID 16) (Dec(strlit "cap")One(YlID 232) (Seq(If YlIJ YlIF panLang.Skip)YlIG)).
Proof. vm_compute;reflexivity. Qed.
Lemma grow_shape:YlIF=Seq push_full(Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq YlIH(DecCall(strlit "ns")One(strlit "scratch_alloc") [Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] (Seq YlIE YlII)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlIK:exists g e,YlIH=If g(Assign Local(strlit "ncap")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YktL:exists g e,push_full=If g(Raise(strlit "EvmErr")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlIL {F} (s u:state 64 F)t e:evaluate(Raise t e,s)=(None,u) ->False.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E.
Qed.
Definition Y89:N:=Eval vm_compute in match YaN(YkVS YkXv) (strlit "scratch_alloc")with Some n=>n|None=>0 end.
Print Y89.
Lemma YlIM {F} (s:state 64 F)args body ls rt:mapped s ->QJ.entry_call s(strlit "scratch_alloc")args body ls rt ->work(set_locals ls(dec_clock s))body Y89.
Proof.
intros M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi(strlit "scratch_alloc"))as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine(YHT _ ps b sh Y89 D _(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W);vm_compute;reflexivity.
Qed.
Definition push_fee:N:=Eval vm_compute in 2000+Y89+(38+96*(32768/8+7)).
Print push_fee.
Theorem YlIN {F} (s:state 64 F)h:mapped s ->eval s(YlID 16)=Some(ValWord h) ->w2n h<=1024 ->work s pushb push_fee.
Proof.
intros M Hh Le;rewrite push_shape.
refine(work_most s _ _ _(YNp s _ _ _ _(100+(Y89+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as<-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
set(s1:=set_var _ _ s)in*;clearbody s1;clear Hh M s.
refine(work_most s1 _ _ _(YNp s1 _ _ _ _(Y89+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V;clear V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
set(s2:=set_var _ _ s1)in*;clearbody s2;clear P1 M1 s1.
refine(work_most s2 _ _ _(flat_seq s2 _ _(Y89+(38+96*(32768/8+7))+1200)200(work_most s2 _ _ _(flat_if s2 _ _ _(Y89+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YlI1 u _ _(YI _ _ _ _ Eu M2)_))_); [| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(work_most _ _ _ _(YlHu _)_);vm_compute;discriminate. }
intros w _ _;rewrite grow_shape.
refine(work_most s2 _ _ _(flat_seq s2 _ _ 100(Y89+(38+96*(32768/8+7))+900) (YlI1 s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as ->.
{ destruct YktL as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2;[destruct(YlIL _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
clear Eu.
refine(work_most s2 _ _ _(YNp s2 _ _ _ _(Y89+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 _.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in*;clearbody s3;clear P2 M2 s2.
refine(work_most s3 _ _ _(flat_seq s3 _ _ 100(Y89+(38+96*(32768/8+7))+600) (YlI1 s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu M3)as M4.
assert(P4:Ya u(strlit "sp")h).
{ destruct YlIK as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2.
- destruct(YlI0 _ _ _ _ E2)as(v3&_& ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(work_most u _ _ _(flat_bind u _ _ _ _ _ Y89((38+96*(32768/8+7))+500) (fun body ls rt En=>YlIM u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z _ Run.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YI _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in*;clearbody s6;clear Run P4 M4 z u.
assert(Arg:eval s6(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in P5;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite P5;reflexivity. }
assert(Small:w2n(h*n2w 32)%w<=32768).
{ rewrite<-(n2w_w2n h),word_mul_n2w,w2n_n2w;refine(N.le_trans _ _ _(N.Div0.mod_le _ _)_);lia. }
refine(work_most s6 _ _ _(flat_seq s6 _ _(100+(38+96*(32768/8+7)))200(work_most s6 _ _ _(flat_call s6 _ _ _(38+96*(32768/8+7)) (or_intror eq_refl)_)_) (fun x Ex=>YlI1 x _ _(YI _ _ _ _ Ex M5)_))_); [|vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
intros b1 l1 r1 En;exact(copy_at s6 _ _ _ _ 32768 b1 l1 r1 M5 Arg Small ltac:(discriminate)En).
Qed.
End Qdc7.
Module Qdc8.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc2 Qdc3 Qau Qdc4 QbJ Qdc5 Qdc6 Qdc7.
  Local Abbreviation work:=(@Qb5.Ybr _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Definition wide_read:N:=Eval vm_compute in 2000+(38+96*(1024/8+7))+(36+65*(1024/8+7)).
Theorem YlIO {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=1024 ->work s readb wide_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(work_most s _ _ _(YNp s _ _ _ _(1+((300+(38+96*(1024/8+7)))+(1+((200+(36+65*(1024/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(work_most s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(1024/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(work_most s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(1024/8+7))) (YlI1 s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YI _ _ _ _ Em M1)as Mm;destruct(YlIB _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(work_most m _ _ _(flat_seq m _ _ 50(30+(38+96*(1024/8+7))) (YlI1 m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu Mm)as Mu;destruct(YlI9 _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(work_most u _ _ _(flat_call u _ _ _(38+96*(1024/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 1024 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(work_most _ _ _ _(YlHu _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YI _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlIB _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlI9 _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlIA _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlIA _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su&b&Ab&Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=1024).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(work_most u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(1024/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(zero_at u _ _ _ 1024 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(work_most _ _ _ _(flat_return _ _)_);vm_compute;discriminate.
Qed.
Print wide_read.
End Qdc8.
Module Qdc9.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qam QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc2 Qdc3 Qau Qdc4 QbJ Qdc5 Qdc6 Qdc7.
Import Parameters.
  Local Abbreviation work:=(@Qb5.Ybr _).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Local Opaque push_fee Y89.
Definition deep {F} (t:state 64 F):Prop:=exists ev h,FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\memory t(ev+n2w 16)%w=panSem.Word h/\1024<w2n h.
Definition doomed {F} (r:option(panSem.result 64)) (t:state 64 F):Prop:=match r with|None|Some(panSem.Return _)=>deep t|Some Error|Some TimeOut|Some(FinalFFI _)=>True|_=>False end.
Lemma YlIP {F} (s t:state 64 F):memory t=memory s ->globals t=globals s ->deep s ->deep t.
Proof. intros M G(ev&h&E&C&L);exists ev,h;rewrite M,G;auto. Qed.
Lemma YlIQ {F} r(s t:state 64 F):memory t=memory s ->globals t=globals s ->doomed r s ->doomed r t.
Proof. intros M G;destruct r as[[]|];cbn;auto;exact(YlIP s t M G). Qed.
  Definition grown {F} h(x:option(panSem.result 64)*state 64 F):Prop:=match fst x with|None=>Ya(snd x) (strlit "sp")h/\w2n h+1<18446744073709551616|Some Error|Some TimeOut=>True|_=>False end.
Lemma YlIR {F} h(s u:state 64 F)p q:evaluate(p,s)=(None,u) ->grown h(evaluate(q,u)) ->grown h(evaluate(Seq p q,s)).
Proof. intros E G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E;exact G. Qed.
Lemma restored {F} (s t:state 64 F)key h:key<>strlit "sp" ->Ya t(strlit "sp")h ->Ya(set_locals(res_var(locals t) (key,FLOOKUP(locals s)key))t) (strlit "sp")h.
Proof.
intros N H;unfold Ya in*;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Q|_];[congruence|exact H].
Qed.
Lemma YlIS {F} h(s:state 64 F)key sh e q v:key<>strlit "sp" ->eval s e=Some v ->grown h(evaluate(q,set_var key v s)) ->grown h(evaluate(Dec key sh e q,s)).
Proof.
intros N V G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;destruct(bool_decide _);[|exact Logic.I].
change(set_locals(locals s|+ (key,v))s)with(set_var key v s).
destruct(evaluate(q,set_var key v s))as[[r|]t]eqn:E;unfold grown in*;cbn[fst snd]in*;[exact G|split;[exact(restored s t key h N(proj1 G))|exact(proj2 G)]].
Qed.
Lemma YlIT {F} h(s:state 64 F)g p q w:eval s g=Some(ValWord w) ->w<>n2w 0 ->grown h(evaluate(p,s)) ->grown h(evaluate(If g p q,s)).
Proof. intros V N G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;cbn[ValWord];destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact G]. Qed.
Lemma YlIU {F} h(s z:state 64 F)key sh f args q body ls rt v:key<>strlit "sp" ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->grown h(evaluate(q,set_var key v(set_locals(locals s)z))) ->grown h(evaluate(DecCall key sh f args q,s)).
Proof.
intros N(vs&A&L&T)B G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,B;destruct(andb _ _);[|exact Logic.I].
destruct(evaluate(q,_))as[[r|]t]eqn:E;unfold grown in*;cbn[fst snd]in*;[exact G|split;[exact(restored s t key h N(proj1 G))|exact(proj2 G)]].
Qed.
Lemma YlIV:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma cell_word {F} (s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[[[a]| |]|];try discriminate E;cbn[mem_load mem_load_f]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E;injection E as<-;destruct(memory s a);eexists;reflexivity.
Qed.
Lemma YlIW {F} h(s:state 64 F):mapped s ->Ya s(strlit "sp")h ->1024<w2n h ->grown h(evaluate(YlIE,s)).
Proof.
intros M Sp Hi;unfold YlIE;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|exact Logic.I].
assert(Shape:exists d c,vs=[ValWord d;ValWord c;ValWord(h*n2w 32)%w] \/exists d,vs=[d;ValWord c;ValWord(h*n2w 32)%w]).
{ cbn[extra.OPT_MMAP]in A.
destruct(eval s(Var Local(strlit "ns")))as[d|];[|discriminate A].
destruct(eval s(YlID 8))as[c|]eqn:Ec;[|discriminate A];destruct(cell_word _ _ _ Ec)as(c' & ->).
assert(Arg:eval s(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in Sp;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Sp;reflexivity. }
rewrite Arg in A;injection A as<-;exists(n2w 0),c';right;exists d;reflexivity. }
assert(Sh:exists d c,vs=[d;ValWord c;ValWord(h*n2w 32)%w]).
{ destruct Shape as(d&c& [->|(d' & ->)]);eauto. }
clear Shape;destruct Sh as(d&c& ->).
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|exact Logic.I].
destruct(clock s=?0);[exact Logic.I|].
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite YlIV in L;destruct(andb _ _)eqn:Ok in L;[|discriminate L].
assert(B:(body,(ls,rt))=(Yh guestFn_memcpy,(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],[d;ValWord c;ValWord(h*n2w 32)%w]),One)))by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>(body,(ls,rt))end)L)).
pose proof(f_equal fst B:body=Yh guestFn_memcpy)as B1;pose proof(f_equal(fun x=>fst(snd x))B:ls=FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],[d;ValWord c;ValWord(h*n2w 32)%w]))as B2;clear B L;rewrite B1,B2;clear B1 B2 body ls.
rewrite fix_clock_evaluate;set(en:=set_locals _ _).
assert(Dw:exists dw,d=ValWord dw).
{ apply andb_true_iff in Ok as(_&Sh);apply bool_decide_spec in Sh;cbn in Sh;destruct d as[[w]| |];[eexists;reflexivity| |];exfalso;inversion Sh;discriminate. }
destruct Dw as(dw& ->).
pose proof(QbEk.YfUl en)as Cases.
destruct(evaluate(Yh guestFn_memcpy,en))as[r t]eqn:E;cbn in Cases.
destruct Cases as[Fatal|(v&Ret)].
- destruct Fatal as[Q|Q];cbn in Q;subst r;exact Logic.I.
- cbn in Ret;subst r.
assert(Lim:w2n(h*n2w 32)%w<=heapEnd+31).
{ refine(QaDB.YbhM en t dw _ v(M:mapped en)_ _ E);unfold en,Ya;cbn[set_locals locals List.map fst ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(negb _);[exact Logic.I|].
split;[exact Sp|cbn[snd]].
rewrite<-(n2w_w2n h),word_mul_n2w,w2n_n2w in Lim.
pose proof(w2n_lt h)as Up;change(dimword 64)with 18446744073709551616 in*.
destruct(N.eq_dec(w2n h)18446744073709551615)as[Q|Q];[|lia].
rewrite Q in Lim;vm_compute in Lim;contradiction Lim;reflexivity.
Qed.
Definition YlIX:prog 64:=If(Cmp Equal(Var Local(strlit "sp")) (panLang.Const(n2w 1024))) (Raise(strlit "EvmErr") (panLang.Const(n2w 3)))panLang.Skip.
Definition YlIY:prog 64:=match YlIG with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition YlIZ:prog 64:=panLang.Store(YfK(strlit "ev")16) (Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)]).
Lemma YlIa:YlIG=Seq YlIX(Seq YlIY(Seq YlIZ(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlIb:exists a e,YlIY=panLang.Store a e. Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlIc:exists a b c d,YlII=Seq(panLang.Store a b) (panLang.Store c d). Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Lemma YlId {F} (s:state 64 F)a e:(exists t,evaluate(panLang.Store a e,s)=(None,t) /\locals t=locals s) \/fst(evaluate(panLang.Store a e,s))=Some Error.
Proof.
destruct(evaluate(panLang.Store a e,s))as[r t]eqn:E;assert(R:r=None \/r=Some Error).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s a)as[[[w]| |]|],(eval s e)as[v|];try(injection E as<- _;right;reflexivity).
destruct(mem_stores _ _ _ _);injection E as<- _;[left|right];reflexivity. }
destruct R as[-> | ->];[left;exists t;split;[reflexivity|exact(proj1(QaM.Ybl _ _ _ _ E))]|right;reflexivity].
Qed.
Lemma YlIe {F} h(s:state 64 F):Ya s(strlit "sp")h ->w2n h+1<18446744073709551616 ->grown h(evaluate(YlII,s)).
Proof.
intros Sp Up;destruct YlIc as(a&b&c&d& ->);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(YlId s a b)as[(t&E&L)|E];[rewrite E|destruct(evaluate(panLang.Store a b,s))as[r t];cbn[fst]in E;subst r;exact Logic.I].
destruct(YlId t c d)as[(u&E2&L2)|E2];[rewrite E2|unfold grown;rewrite E2;exact Logic.I].
split;[unfold Ya;cbn[snd];rewrite L2,L;exact Sp|exact Up].
Qed.
Lemma YlIf {F} (s t:state 64 F)h r:Ya s(strlit "sp")h ->1024<w2n h ->w2n h+1<18446744073709551616 ->evaluate(YlIG,s)=(r,t) ->doomed r t/\r<>None.
Proof.
intros Sp Hi Up E;rewrite YlIa in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(T:evaluate(YlIX,s)=(None,s)).
{ unfold YlIX;rewrite evaluate_eqn;cbn[evaluate_body eval lookup_kvar];unfold Ya in Sp;rewrite Sp;cbn[ValWord].
assert(N:asm.word_cmp Equal h(n2w 1024)=false).
{ cbn[asm.word_cmp];apply bool_decide_eq_false_2;intros ->;vm_compute in Hi;discriminate Hi. }
rewrite N;rewrite bool_decide_eq_true_2 by reflexivity;cbn[negb];rewrite evaluate_eqn;reflexivity. }
rewrite T in E;clear T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct YlIb as(a&e&Q);rewrite Q in E;clear Q.
destruct(YlId s a e)as[(m&Em&L)|Em];[rewrite Em in E|destruct(evaluate(panLang.Store a e,s))as[r1 t1];cbn[fst]in Em;subst r1;injection E as<- <-;split;[exact Logic.I|discriminate]].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Sm:Ya m(strlit "sp")h)by(unfold Ya;rewrite L;exact Sp).
destruct(YlId m(YfK(strlit "ev")16) (Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))as[(u&Eu&Lu)|Eu];fold YlIZ in Eu; [rewrite Eu in E|destruct(evaluate(YlIZ,m))as[r1 t1];cbn[fst]in Eu;subst r1;injection E as<- <-;split;[exact Logic.I|discriminate]].
assert(Dp:deep u).
{ destruct(FLOOKUP(globals m)(strlit "ev"))as[ve|]eqn:Ge.
2:{ exfalso;unfold YlIZ,YfK in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in Eu;rewrite Ge in Eu;discriminate Eu. }
assert(Ve:exists ev,ve=ValWord ev).
{ unfold YlIZ,YfK in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in Eu;rewrite Ge in Eu;destruct ve as[[w]| |];[eexists;reflexivity| |];cbn in Eu;discriminate Eu. }
destruct Ve as(ev& ->).
assert(V:eval m(Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(h+n2w 1)%w)).
{ unfold Ya in Sm;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Sm;change(Some(ValWord(h+(n2w 1+n2w 0))%w)=Some(ValWord(h+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(QaH.YbS _ _ _ _ _ _(YdJ m(strlit "ev")ev 16 Ge)V Eu)as(_&Cell&_).
exists ev,(h+n2w 1)%w;split;[rewrite(proj2(QaM.Ybl _ _ _ _ Eu));exact Ge|split;[exact Cell|]].
rewrite<-(n2w_w2n h),word_add_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- <-;(split;[|discriminate]);[exact Dp|exact Logic.I].
Qed.
Lemma YlIg {F} (s:state 64 F)key sh e q v:eval s e=Some v ->(forall r t,evaluate(q,set_var key v s)=(r,t) ->doomed r t/\r<>None) ->forall r t,evaluate(Dec key sh e q,s)=(r,t) ->doomed r t/\r<>None.
Proof.
intros V H r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _)in E;[|injection E as<- <-;split;[exact Logic.I|discriminate]].
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in E.
destruct(evaluate(q,set_var key v s))as[r1 t1]eqn:Q;injection E as<- <-;destruct(H _ _ eq_refl)as(D&N).
split;[exact(YlIQ r1 t1 _ eq_refl eq_refl D)|exact N].
Qed.
Lemma YlIh {F} (s:state 64 F)p h:1024<w2n h ->grown h(evaluate(p,s)) ->forall r t,evaluate(Seq p YlIG,s)=(r,t) ->doomed r t/\r<>None.
Proof.
intros Hi G r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u];cbn in G.
- injection E as<- <-;destruct o;try contradiction G;(split;[exact Logic.I|discriminate]).
- exact(YlIf u t h r(proj1 G)Hi(proj2 G)E).
Qed.
  Theorem YlIi {F} (s:state 64 F)h:mapped s ->eval s(YlID 16)=Some(ValWord h) ->1024<w2n h -> (forall r t,evaluate(pushb,s)=(r,t) ->doomed r t ->r<>None ->False) ->work s pushb push_fee.
Proof.
intros M Hh Hi Not;rewrite push_shape in*.
refine(work_most s _ _ _(YNp s _ _ _ _(100+(Y89+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as<-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
pose proof(YlIg s(strlit "sp")One(YlID 16) (Dec(strlit "cap")One(YlID 232) (Seq(If YlIJ YlIF panLang.Skip)YlIG))_ Hh)as K1.
set(s1:=set_var _ _ s)in*.
assert(N1:(forall r t,evaluate(Dec(strlit "cap")One(YlID 232) (Seq(If YlIJ YlIF panLang.Skip)YlIG),s1)=(r,t) ->doomed r t/\r<>None) ->False).
{ intro H;destruct(evaluate(Dec(strlit "sp")One(YlID 16) (Dec(strlit "cap")One(YlID 232) (Seq(If YlIJ YlIF panLang.Skip)YlIG)),s))as[r t]eqn:E;destruct(K1 H _ _ eq_refl)as(D&N);exact(Not r t eq_refl D N). }
clearbody s1;clear K1 Not Hh M s.
refine(work_most s1 _ _ _(YNp s1 _ _ _ _(Y89+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
assert(N2:grown h(evaluate(If YlIJ YlIF panLang.Skip,set_var(strlit "cap")v s1)) ->False)by(intro G;exact(N1(YlIg s1 _ One _ _ v V(YlIh _ _ h Hi G)))).
set(s2:=set_var _ _ s1)in*;clearbody s2;clear V N1 P1 M1 s1.
refine(work_most s2 _ _ _(flat_seq s2 _ _(Y89+(38+96*(32768/8+7))+1200)200(work_most s2 _ _ _(flat_if s2 _ _ _(Y89+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YlI1 u _ _(YI _ _ _ _ Eu M2)_))_); [| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(work_most _ _ _ _(YlHu _)_);vm_compute;discriminate. }
intros w W Nz;assert(N3:grown h(evaluate(YlIF,s2)) ->False)by(intro G;exact(N2(YlIT h s2 _ _ _ w W Nz G)));clear N2 W Nz w.
rewrite grow_shape in*.
refine(work_most s2 _ _ _(flat_seq s2 _ _ 100(Y89+(38+96*(32768/8+7))+900) (YlI1 s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as Q0.
{ destruct YktL as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2;[destruct(YlIL _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
rewrite Q0 in*;clear Q0 u.
pose proof(fun G=>N3(YlIR h s2 s2 _ _ Eu G))as N4;clear Eu N3.
refine(work_most s2 _ _ _(YNp s2 _ _ _ _(Y89+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 V2.
pose proof(fun G=>N4(YlIS h s2(strlit "ncap")One _ _ v2 ltac:(discriminate)V2 G))as N5;clear V2 N4.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in*;clearbody s3;clear P2 M2 s2.
refine(work_most s3 _ _ _(flat_seq s3 _ _ 100(Y89+(38+96*(32768/8+7))+600) (YlI1 s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu M3)as M4.
pose proof(fun G=>N5(YlIR h s3 u _ _ Eu G))as N6;clear N5.
assert(P4:Ya u(strlit "sp")h).
{ destruct YlIK as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2.
- destruct(YlI0 _ _ _ _ E2)as(v3&_& ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(work_most u _ _ _(flat_bind u _ _ _ _ _ Y89((38+96*(32768/8+7))+500) (fun body ls rt En=>YlIM u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z Ent Run.
pose proof(fun G=>N6(YlIU h u z(strlit "ns")One _ _ _ body ls rt v3 ltac:(discriminate)Ent Run G))as N7;clear N6 Ent.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YI _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in*;clearbody s6;clear Run P4 M4 z u.
exfalso;apply N7;pose proof(YlIW h s6 M5 P5 Hi)as G.
destruct(evaluate(YlIE,s6))as[[o|]u]eqn:Eu.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eu;exact G.
- exact(YlIR h s6 u _ _ Eu(YlIe h u(proj1 G) (proj2 G))).
Qed.
  Theorem YlIj {F} (s:state 64 F):mapped s ->(forall r t,evaluate(pushb,s)=(r,t) ->doomed r t ->r<>None ->False) ->work s pushb push_fee.
Proof.
intros M Not;destruct(eval s(YlID 16))as[v|]eqn:V.
- destruct(cell_word _ _ _ V)as(h& ->);destruct(N.le_gt_cases(w2n h)1024)as[L|L];[exact(YlIN s h M V L)|exact(YlIi s h M V L Not)].
- exfalso;destruct(evaluate(pushb,s))as[r t]eqn:E;pose proof E as E0;rewrite push_shape,evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite V in E0;injection E0 as<- <-.
exact(Not _ _ eq_refl Logic.I ltac:(discriminate)).
Qed.
End Qdc9.
Module QdcA.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe3 QaA QbY QT QN QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc3 Qau QbJ Qdc5 Qdc7 QJ Qbd QiX.
Local Opaque push_fee.
  Fixpoint callees(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(callees a) (callees b) |Dec _ _ _ b|While _ b=>callees b|DecCall _ _ f _ b=>f::callees b|panLang.Call kind f _=>f::match kind with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Definition isin(f:mlstring)l:=List.existsb(YeA f)l.
Definition body_of f:prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Fixpoint close fuel(seen todo:list mlstring):=match fuel with O=>seen|S n=>match todo with[]=>seen|f::r=>if isin f seen then close n seen r else close n(f::seen) (List.app(callees(body_of f))r)end end.
Definition YlIk:=strlit "stack_push".
Definition YlIl:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_create";"op_create2"].
Definition below:list mlstring:=Eval vm_compute in close 20000[] (List.filter(fun f=>negb(isin f YlIl)) (callees dispatcher)).
Definition pushers:list mlstring:=Eval vm_compute in List.filter(fun f=>isin YlIk(close 20000[] [f]))below.
Definition touches(p:prog 64):bool:=List.existsb(fun f=>isin f pushers) (callees p).
  Definition marked(p:prog 64):bool:=match p with Dec x _ _ _=>andb(YeA x(strlit "sp")) (isin(strlit "scratch_alloc") (callees p))|_=>false end.
Definition hot p:=orb(touches p) (marked p).
Fixpoint calm(p:prog 64):bool:=match p with|Seq a b=>andb(calm a) (calm b) |panLang.Skip|panLang.Return _=>true|panLang.Call(Some(None,None))f _=>YeA f(strlit "pc_add") |_=>false end.
Fixpoint exits(p:prog 64):bool:=match p with panLang.Return _=>true|Seq a b=>orb(exits a) (exits b)|_=>false end.
  Fixpoint strong(p:prog 64):bool:=match p with|Seq a b=>andb(orb(negb(touches a)) (orb(strong a) (exits b))) (orb(negb(touches b)) (strong b)) |If _ a b=>andb(orb(negb(touches a)) (strong a)) (orb(negb(touches b)) (strong b)) |Dec _ _ _ b=>orb(negb(touches b)) (strong b) |DecCall _ _ f _ b=>andb(orb(negb(isin f pushers)) (exits b)) (orb(negb(touches b)) (strong b)) |panLang.Call kind f _=>match kind with None=>true|_=>negb(isin f pushers)end|_=>true end.
  Definition test(o:option(word 64)) (g:exp 64):option bool:=match o,g with|Some v,Cmp c(Var Local x) (panLang.Const w)=>if YeA x(strlit "op")then Some(asm.word_cmp c v w)else None|_,_=>None end.
Definition sub(q:prog 64) (ok:bool):bool:=andb(negb(marked q))ok.
Fixpoint fits(o:option(word 64)) (p:prog 64):bool:=match p with|Seq a b=>andb(andb(sub a(fits o a)) (sub b(fits(if QaO.framed(strlit "op")a then o else None)b))) (orb(negb(touches a)) (orb(strong a) (calm b))) |If g a b=>match test o g with Some true=>sub a(fits o a)|Some false=>sub b(fits o b)|None=>andb(sub a(fits o a)) (sub b(fits o b))end|Dec _ _ _ b=>sub b(fits None b) |While _ b=>andb(sub b(fits None b)) (negb(touches b)) |DecCall _ _ f _ b=>andb(isin f below) (andb(sub b(fits None b)) (orb(negb(isin f pushers)) (calm b))) |panLang.Call kind f _=>andb(isin f below)match kind with|None|Some(None,None)=>true|Some(_,None)=>negb(isin f pushers) |Some(_,Some(_,(_,h)))=>andb(negb(isin f pushers)) (andb(sub h(fits None h)) (negb(touches h)))end|_=>true end.
Definition row_ok(a:mlstring*(list(decname*shape)*(prog 64*shape))):bool:=orb(negb(isin(fst a)below)) (andb(fits None(fst(snd(snd a)))) (orb(negb(hot(fst(snd(snd a))))) (isin(fst a)pushers))).
Example rows_ok:List.forallb row_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlIm:=[240;241;242;244;245;250].
Example dispatch_ok:List.forallb(fun n=>orb(List.existsb(N.eqb n)YlIm) (fits(Some(n2w n))dispatcher)) (List.map N.of_nat(List.seq 0 256))=true.
Proof. vm_compute;reflexivity. Qed.
Example push_marked:hot(Yh guestFn_stack_push)=true. Proof. vm_compute;reflexivity. Qed.
End QdcA.
Module QdcB.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Qdc3 Qau QbJ Qdc5 Qdc7 Qdc9 QJ Qbd QiX QdcA.
Import QkB.
Local Opaque push_fee YlIk below pushers YlIl YlIm marked dispatcher.
  Lemma touches_app a b(p:prog 64):callees p=List.app(callees a) (callees b) ->touches p=orb(touches a) (touches b).
Proof. intro E;unfold touches;rewrite E;apply List.existsb_app. Qed.
Lemma cool q ok:sub q ok=true ->ok=true/\(hot q=true ->touches q=true).
Proof. unfold sub,hot;intro H;apply andb_true_iff in H as(A&B);split;[exact B|intro T;apply orb_true_iff in T as[T|T];[exact T|rewrite T in A;discriminate A]]. Qed.
Section Tail.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma YlIn:exists a e c,Yh guestFn_pc_add=Seq(panLang.Store a e) (panLang.Return(panLang.Const c)).
Proof. do 3 eexists;vm_compute;reflexivity. Qed.
Lemma YlIo:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlIp s r t:deep s ->evaluate(Yh guestFn_pc_add,s)=(r,t) ->r=Some Error \/exists v,r=Some(panSem.Return v) /\deep t.
Proof.
intros(ev&h&Ge&C&L)E;assert(R:r=Some Error \/exists v,r=Some(panSem.Return v)).
{ destruct YlIn as(a&e&c&Q);rewrite Q in E;clear Q.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(YlId s a e)as[(m&Em&_)|Em].
- rewrite Em in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;[right;eexists;reflexivity|left;reflexivity].
- destruct(evaluate(panLang.Store a e,s))as[r1 t1];cbn[fst]in Em;subst r1;injection E as<- _;left;reflexivity. }
destruct R as[R|(v& ->)];[left;exact R|right;exists v;split;[reflexivity|]].
destruct(QBk.YaT0 s t ev v 16 ltac:(reflexivity)ltac:(discriminate)Ge E)as(K&G).
exists ev,h;rewrite G,K;auto.
Qed.
Lemma YlIq s f(vs:list(panSem.v 64)) (body:prog 64)ls rt:mapped s ->panSem.lookup_code(panSem.code s)f vs=Some(body,(ls,rt)) ->exists ps,FLOOKUP Yi f=Some(ps,(body,rt)).
Proof.
intros M L;rewrite(proj1 M)in L;unfold panSem.lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh]]|];[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- _<-;eexists;reflexivity.
Qed.
  Lemma call_ends s kind f args body ls rt r t:kind=None \/kind=Some(None,None) ->entry_call s f args body ls rt -> (forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->doomed r t) ->evaluate(panLang.Call kind f args,s)=(r,t) ->doomed r t/\(kind=None ->r<>None).
Proof.
intros Kd(vs&A&L&T)H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate in E;destruct(evaluate(body,_))as[r1 t1];specialize(H _ _ eq_refl).
destruct r1 as[[]|];cbn[doomed]in H;try contradiction H;try(injection E as<- <-;split;[exact Logic.I|discriminate]).
destruct(negb _)in E;[injection E as<- <-;split;[exact Logic.I|discriminate]|].
destruct Kd as[-> | ->];injection E as<- <-;(split;[exact(YlIP t1 _ eq_refl eq_refl H)|discriminate]).
Qed.
Lemma calm_ends p:forall s r t,calm p=true ->mapped s ->deep s ->evaluate(p,s)=(r,t) ->doomed r t/\(exits p=true ->r<>None).
Proof.
induction p;intros st r t C M D E;try discriminate C.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[exact D|discriminate].
- cbn[calm]in C;apply andb_true_iff in C as(A&B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[r1 u]eqn:E1;destruct(IHp1 _ _ _ A M D E1)as(D1&N1).
destruct r1 as[o|];[injection E as<- <-;split;[exact D1|discriminate]|].
destruct(IHp2 _ _ _ B(YI _ _ _ _ E1 M)D1 E)as(D2&N2);split;[exact D2|].
cbn[exits];intro X;apply orb_true_iff in X as[X|X];[destruct(N1 X eq_refl)|exact(N2 X)].
- cbn[calm]in C;destruct o as[[[?|] [?|]]|];try discriminate C;split;[|discriminate].
assert(Q:m=strlit "pc_add")by exact(YkeN _ _ C);subst m;clear C.
destruct(classic(exists body ls rt,entry_call st(strlit "pc_add")l body ls rt))as[(body&ls&rt&En)|No].
+refine(proj1(call_ends st(Some(None,None))_ _ body ls rt r t(or_intror eq_refl)En _ E)).
intros r1 t1 E1;destruct En as(vs&A&L&T);destruct(YlIq _ _ _ _ _ _ M L)as(ps&K);rewrite YlIo in K.
pose proof(f_equal(fun o=>match o with Some(_,(b,_))=>b|None=>body end)K:Yh guestFn_pc_add=body)as B;rewrite<-B in E1.
destruct(YlIp _ _ _(YlIP st(set_locals ls(dec_clock st))eq_refl eq_refl D)E1)as[->|(v& -> &Dt)];[exact Logic.I|exact Dt].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Logic.I].
destruct(panSem.lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact Logic.I].
destruct(clock st=?0)eqn:T;[injection E as<- <-;exact Logic.I|].
exfalso;apply No;exists body,ls,rt,vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact T]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)in E|];injection E as<- <-;split;try discriminate;try exact Logic.I;exact(YlIP st _ eq_refl eq_refl D).
Qed.
Definition Ends q u:=forall r t,evaluate(q,u)=(r,t) ->doomed r t/\(strong q=true ->r<>None).
Definition Kept o p s:=(forall v,o=Some v ->FLOOKUP(locals s)(strlit "op")=Some(ValWord v)) /\fits o p=true.
Lemma kept_none p s:fits None p=true ->Kept None p s.
Proof. intro H;split;[intros v Q;discriminate Q|exact H]. Qed.
Lemma test_sound o g s c:(forall v,o=Some v ->FLOOKUP(locals s)(strlit "op")=Some(ValWord v)) ->test o g=Some c ->eval s g=Some(ValWord(if c then n2w 1 else n2w 0)).
Proof.
intros K T;destruct o as[v|];[|discriminate T];specialize(K v eq_refl).
destruct g as[| | | | | | | | | | | |c0 g1 g2| | |];try discriminate T;destruct g1 as[|[]x| | | | | | | | | | | | | |];try discriminate T;destruct g2;try discriminate T;cbn[test]in T.
destruct(YeA x(strlit "op"))eqn:Q;[|discriminate T];injection T as<-;rewrite(YkeN _ _ Q).
cbn[eval lookup_kvar];rewrite K;reflexivity.
Qed.
Lemma body_kept s f args body ls rt:mapped s ->entry_call s f args body ls rt ->isin f below=true ->fits None body=true/\(hot body=true ->isin f pushers=true).
Proof.
intros M(vs&_&L&_)B;destruct(YlIq _ _ _ _ _ _ M L)as(ps&K).
pose proof(proj1(List.forallb_forall _ _)rows_ok _(Qro.guest_table_in _ _ K))as R;unfold row_ok in R;cbn[fst snd]in R;rewrite B in R;cbn[negb orb]in R.
apply andb_true_iff in R as(A&H);split;[exact A|intro T;rewrite T in H;exact H].
Qed.
Lemma restore_doomed r t s key:doomed r t ->doomed r(set_locals(res_var(locals t) (key,FLOOKUP(locals s)key))t).
Proof. exact(YlIQ r t _ eq_refl eq_refl). Qed.
Ltac not_hot T Q:=exfalso;let W:=fresh in pose proof(proj2(cool _ _ Q)T)as W;congruence.
Theorem back o p s q u:mapped s ->Kept o p s ->child_run p s q u ->exists o',Kept o' q u/\(hot q=true ->Ends q u ->touches p=true/\Ends p s).
Proof.
intros M(Ko&Fp)Run;destruct Run as[x sh e p s val V Sh|p q s|p q s u E|g p q s w G|kind f args s body ls rt En|key sh f args q s body ls rt En|g p s w G Nz Tk|g p s w r u G Nz Tk E R|dst tag key h f args s body ls rt exn u sh En E Fl Shp Va|key sh f args q s body ls rt val u En E S1 S2];cbn[fits]in Fp.
- destruct(cool _ _ Fp)as(Fb&Hb);exists None;split;[exact(kept_none _ _ Fb)|intros T H;pose proof(Hb T)as Tb;split;[exact Tb|]].
intros r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _)in E;[|injection E as<- <-;split;[exact Logic.I|discriminate]].
change(set_locals(locals s|+ (x,val))s)with(set_var x val s)in E;destruct(evaluate(p,set_var x val s))as[r1 t1]eqn:Q;injection E as<- <-;destruct(H _ _ Q)as(D&N).
split;[exact(restore_doomed r1 t1 s x D)|cbn[strong];rewrite Tb;exact N].
- apply andb_true_iff in Fp as(Fp&Tail);apply andb_true_iff in Fp as(Fa&_);destruct(cool _ _ Fa)as(Fa' &Ha).
exists o;split;[exact(conj Ko Fa')|intros T H;pose proof(Ha T)as Ta;split;[rewrite(touches_app p q(Seq p q)eq_refl),Ta;reflexivity|]].
rewrite Ta in Tail;cbn[negb orb]in Tail.
intros r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p,s))as[r1 u]eqn:Q;destruct(H _ _ Q)as(D&N).
destruct r1 as[z|];[injection E as<- <-;split;[exact D|discriminate]|].
destruct(strong p)eqn:Sp;[destruct(N eq_refl eq_refl)|cbn[orb]in Tail].
destruct(calm_ends q u r t Tail(YI _ _ _ _ Q M)D E)as(D2&N2);split;[exact D2|].
cbn[strong];rewrite Ta,Sp;cbn[negb orb];intro X;apply andb_true_iff in X as(X&_);exact(N2 X).
- apply andb_true_iff in Fp as(Fp&_);apply andb_true_iff in Fp as(_&Fb);destruct(cool _ _ Fb)as(Fb' &Hb).
exists(if QaO.framed(strlit "op")p then o else None);split;[split;[|exact Fb']|].
{ intros v Q;destruct(QaO.framed(strlit "op")p)eqn:Fr;[|discriminate Q].
rewrite(QaO.Ybf(strlit "op")p Fr s u None E Logic.I);exact(Ko v Q). }
intros T H;pose proof(Hb T)as Tb;split;[rewrite(touches_app p q(Seq p q)eq_refl),Tb;apply orb_true_r|].
intros r t E2;rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate,E in E2;destruct(H _ _ E2)as(D&N).
split;[exact D|cbn[strong];rewrite Tb;cbn[negb orb];intro X;apply andb_true_iff in X as(_&X);exact(N X)].
- assert(Ch:sub(if negb(bool_decide(w=n2w 0))then p else q) (fits o(if negb(bool_decide(w=n2w 0))then p else q))=true).
{ destruct(test o g)as[c|]eqn:Te.
- rewrite(test_sound o g s c Ko Te)in G;injection G as<-;destruct c;exact Fp.
- apply andb_true_iff in Fp as(A&B);destruct(negb _);assumption. }
destruct(cool _ _ Ch)as(Fc&Hc);exists o;split;[exact(conj Ko Fc)|intros T H;pose proof(Hc T)as Tc].
split;[rewrite(touches_app p q(If g p q)eq_refl);destruct(negb _);rewrite Tc;[reflexivity|apply orb_true_r]|].
intros r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E.
destruct(negb _);destruct(H _ _ E)as(D&N);(split;[exact D|cbn[strong];rewrite Tc;cbn[negb orb];intro X;apply andb_true_iff in X as(X1&X2);apply N;assumption]).
- apply andb_true_iff in Fp as(Bf&Kd);destruct(body_kept _ _ _ _ _ _ M En Bf)as(Fb&Hb).
exists None;split;[exact(kept_none _ _ Fb)|intros T H;pose proof(Hb T)as Pf].
assert(Kk:kind=None \/kind=Some(None,None)).
{ destruct kind as[[[d|] [[tag[k h]]|]]|];auto;rewrite Pf in Kd;discriminate Kd. }
split;[unfold touches;cbn[callees List.existsb];rewrite Pf;reflexivity|].
intros r t E;destruct(call_ends s kind f args body ls rt r t Kk En(fun r t Q=>proj1(H r t Q))E)as(D&N);split;[exact D|].
destruct Kk as[-> | ->];cbn[strong];[intros _;exact(N eq_refl)|rewrite Pf;discriminate].
- apply andb_true_iff in Fp as(Bf&Fp);apply andb_true_iff in Fp as(_&Tail);destruct(body_kept _ _ _ _ _ _ M En Bf)as(Fb&Hb).
exists None;split;[exact(kept_none _ _ Fb)|intros T H;pose proof(Hb T)as Pf;rewrite Pf in Tail;cbn[negb orb]in Tail].
split;[unfold touches;cbn[callees List.existsb];rewrite Pf;reflexivity|].
intros r t E;destruct En as(vs&A&L&Tk);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate in E;destruct(evaluate(body,_))as[r1 t1]eqn:Eb;destruct(H _ _ Eb)as(D&_).
destruct r1 as[[]|];cbn[doomed]in D;try contradiction D;try(injection E as<- <-;split;[exact Logic.I|discriminate]).
destruct(andb _ _)in E;[|injection E as<- <-;split;[exact Logic.I|discriminate]].
match type of E with context[evaluate(q,?z)]=>destruct(evaluate(q,z))as[r2 t2]eqn:Eq;destruct(calm_ends q z r2 t2 Tail(YI _ _ _ _ Eb(M:mapped(set_locals ls(dec_clock s)))) (YlIP t1 z eq_refl eq_refl D)Eq)as(D2&N2)end.
injection E as<- <-;split;[exact(restore_doomed r2 t2 s key D2)|cbn[strong];rewrite Pf;cbn[negb orb];intro X;apply andb_true_iff in X as(X&_);exact(N2 X)].
- apply andb_true_iff in Fp as(Fb&Nt);destruct(cool _ _ Fb)as(Fb' &Hb);exists None;split;[exact(kept_none _ _ Fb')|intro T;exfalso;rewrite(Hb T)in Nt;discriminate Nt].
- exists None;split;[exact(kept_none(While g p)u Fp)|intro T;exfalso;apply andb_true_iff in Fp as(_&Nt);unfold hot in T;change(touches(While g p))with(touches p)in T;destruct(touches p);[discriminate Nt|];vm_compute in T;discriminate T].
- apply andb_true_iff in Fp as(_&Kd);destruct dst;apply andb_true_iff in Kd as(_&Kd);apply andb_true_iff in Kd as(Fh&Nt);destruct(cool _ _ Fh)as(Fh' &Hh);exists None;(split;[exact(kept_none _ _ Fh')|intro T;exfalso;rewrite(Hh T)in Nt;discriminate Nt]).
- apply andb_true_iff in Fp as(_&Fp);apply andb_true_iff in Fp as(Fq&_);destruct(cool _ _ Fq)as(Fq' &Hq);exists None;split;[exact(kept_none _ _ Fq')|intros T H;pose proof(Hq T)as Tq].
split;[unfold touches in*;cbn[callees List.existsb];rewrite Tq;apply orb_true_r|].
intros r t E2;destruct En as(vs&A&L&Tk);rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite A,L in E2;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,E in E2;rewrite(bool_decide_eq_true_2(shape_of val=sh)S1),(bool_decide_eq_true_2(shape_of val=rt)S2)in E2;cbn[andb]in E2.
destruct(evaluate(q,_))as[r2 t2]eqn:Eq;destruct(H _ _ Eq)as(D2&N2);injection E2 as<- <-;split;[exact(restore_doomed r2 t2 s key D2)|cbn[strong];rewrite Tq;cbn[negb orb];intro X;apply andb_true_iff in X as(_&X);exact(N2 X)].
Qed.
Theorem back_path root start o:mapped start ->Kept o root start ->forall q u,reached root start q u ->mapped u/\exists o',Kept o' q u/\(hot q=true ->Ends q u ->Ends root start).
Proof.
intros M K q u R;induction R as[|p s q u R IH C].
- split;[exact M|exists o;split;[exact K|auto]].
- destruct IH as(Ms&o1&K1&H1);split;[exact(Qac.path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ R C))|].
destruct(back o1 p s q u Ms K1 C)as(o2&K2&H2);exists o2;split;[exact K2|intros T E;destruct(H2 T E)as(Tp&Ep)].
apply H1;[unfold hot;rewrite Tp;reflexivity|exact Ep].
Qed.
  Theorem dispatched_push(start:state 64 F) (b:word 8)r z:mapped start ->Ya start(strlit "op") (w2w b) ->~List.In(w2n b)YlIm ->evaluate(dispatcher,start)=(r,z) ->~doomed r z ->Ya9 dispatcher start(YlIk,push_fee).
Proof.
intros M Op Out E Not ps p sh D s r1 t1 k R Ms E1 Nt W;cbn[fst snd]in*.
assert(Kn:FLOOKUP Yi YlIk=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
rewrite D in Kn;pose proof(f_equal(fun o=>match o with Some(_,(b0,_))=>b0|None=>p end)Kn:p=Yh guestFn_stack_push)as ->;clear Kn D.
assert(Fits:fits(Some(w2w b))dispatcher=true).
{ pose proof(proj1(List.forallb_forall _ _)dispatch_ok(w2n b))as Q;cbv beta in Q.
assert(In:List.In(w2n b) (List.map N.of_nat(List.seq 0 256))).
{ apply List.in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|apply List.in_seq;pose proof(w2n_lt b)as L;change(dimword 8)with 256 in L;lia]. }
specialize(Q In);apply orb_true_iff in Q as[Q|Q];[exfalso;apply Out;apply List.existsb_exists in Q as(x&I&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact I|exact Q]. }
assert(Kr:Kept(Some(w2w b))dispatcher start)by(split;[intros v Q;injection Q as<-;exact Op|exact Fits]).
destruct(back_path dispatcher start _ M Kr _ _ R)as(_&o&_&H).
refine(YlIj s Ms _ r1 t1 k E1 Nt W).
intros r2 t2 E2 D2 N2;apply Not;refine(proj1(H push_marked _ r z E)).
intros r3 t3 E3;rewrite E2 in E3;injection E3 as<- <-;split;[exact D2|intros _;exact N2].
Qed.
End Tail.
End QdcB.
Module QdcC.
Import Base Classical.
Import list.
Import alist.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb Qao Qam Qa6 QuP Qab QbU Qrh QY QaA QbY Qbd QgM Qlk Qcn QaF QaR QfC Qap QN QT QU QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI Qln Qny Qwv QkB Qgr.
Open Scope N_scope.
Import Qrh QAz QQ Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Open Scope N_scope.
Import Ql7.
Local Opaque evaluate source_work Yi Yqd sharp_rows Yfb walk Yb8 YkV3 known.
Import QGX.
Import Qdc9 QdcA QdcB.
Local Opaque deep YlIk Qdc7.push_fee Qdc7.short_read.
    Definition read_row:YbU:=(strlit "buffer_read",([top;top;top;(0,32);top],Qdc7.short_read)).
Lemma YlIr:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",panLang.One);(strlit "buf_len",panLang.One);(strlit "start",panLang.One);(strlit "size",panLang.One);(strlit "out",panLang.One)],(Yh guestFn_buffer_read,panLang.One)).
Proof. vm_compute;reflexivity. Qed.
  Definition short_row:row:=(strlit "buffer_read",([top;top;top;(0,32);top],(Qdc7.short_read,top))).
Definition YlIs P f args:=known(Yb8 P) (short_row::sharp_rows)f args.
Lemma YlIt {F} (s:state 64 F)vs ps body sh:FLOOKUP Yi(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged[top;top;top;(0,32);top]vs ->body=Yh guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=32.
Proof.
intros D Loc Sh Rg;rewrite YlIr in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_buffer_read=body)as E2.
rewrite<-E1 in Loc,Sh;split;[exact(eq_sym E2)|clear D E1 E2].
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|v0[|v1[|v2[|v3[|v4[|v5 vs]]]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? _ R3];inversion_clear R3 as[|? ? ? ? R4 _].
assert(W:exists sz,v3=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 3 l panLang.One)Sh)as Q;cbn in Q;destruct v3 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);exists sz;split;[|destruct R4 as(_&R4);exact R4].
unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Transparent known.
Lemma YlIu {F} root(start:state 64 F)P:List.Forall(Ya9 root start)P ->forall f args out,YlIs P f args=Some out ->Yw6 root start f args out.
Proof.
intros G f args out Q;unfold YlIs,known in Q;cbn[row_of short_row]in Q.
destruct(andb _ _)eqn:Hit.
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(YkeN _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(YlIt s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(Qdc7.YlIC s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- exact(Yi1 root start P G f args out Q).
Qed.
Local Opaque known.
Lemma YlIv {F} root(start:state 64 F)q e a:reached root start q e ->Ya9 root start a ->Ya9 q e a.
Proof. intros R G ps p sh D s r t k At;exact(G ps p sh D s r t k(reached_trans _ _ _ _ _ _ R At)). Qed.
Lemma rate_below {F} C root(start:state 64 F)q e a:reached root start q e ->Ycq C root start a ->Ycq C q e a.
Proof. intros R G ps p sh D s vs At;exact(G ps p sh D s vs(reached_trans _ _ _ _ _ _ R At)). Qed.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YlIw(s:state 64 F)pc(b:word 8):=YaY(Ybg(YaX s)pc) (w2w b).
Lemma YlIx(s t u z:state 64 F):Yl t=Yl u ->u=set_locals(locals s)z ->deep z ->deep t.
Proof.
intros Same U D;refine(YlIP z t _ _ D).
- change(memory(Yl t)=memory z);rewrite Same,U;reflexivity.
- change(globals(Yl t)=globals z);rewrite Same,U;reflexivity.
Qed.
  Theorem YlIy(s t:state 64 F)k pc b:mapped s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~YbE s t k ->~deep t ->eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) ->~List.In(w2n b)YlIm ->Ya9 dispatcher(YlIw s pc b) (YlIk,Qdc7.push_fee).
Proof.
intros M Run W NC Nd Pc0 Byte0 Out.
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc' &u&b' &j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
assert(pc'=pc)as ->by congruence;rewrite Byte0 in Byte.
set(at_call:=Ybg(YaX s)pc)in*.
destruct(YgS at_call u _ j' (proj1 M)Byte0(ltac:(first[exact Go]))J')as(z&j&J&Ends).
unfold YlIw;fold at_call.
set(e:=YaY at_call(w2w b))in*.
assert(Op:Ya e(strlit "op") (w2w b))by(unfold Ya,e,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
destruct Ends as[(rv&E&U&_)|(exn&h&E&_)];(refine(dispatched_push e b _ z(M:mapped e)Op Out E _);cbn[doomed];[]).
- intro D;exact(Nd(YlIx _ _ _ _ Same U D)).
- intro D;exact D.
Qed.
Theorem YlIz R C P skip rs n:(forall b,List.In b YlIm ->listed skip b=true) ->YiY R C P skip rs=Some n ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~deep t -> (forall e,reached root start dispatcher e ->Ya9 dispatcher e(YlIk,Qdc7.push_fee) ->List.Forall(Ya9 dispatcher e)P/\List.Forall(Ycq C dispatcher e)R) ->has_heap t/\room t<=room s/\ (k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Proof.
intros Skips Q s t k At M Heap Run W Nd Rows;unfold YiY in Q.
destruct(YeC _ s t None YLt M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ YkeF)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(Yyg _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbE s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
pose proof(YlIy s t k pc b M Run W NC Nd Pc Byte)as Push;unfold YlIw in Push.
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (YkeG b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YDW _ _ _ a Most Ia)as(x&X&L).
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
destruct(Rows entry There(Push(fun I=>Bool.eq_true_false_abs _(Skips _ I)Open)))as(G&Valid).
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
unfold YJk in X.
destruct(walk_ok C _ Yfb _ dispatcher entry(Yi1 _ _ P G) (YjR _ _) (Ynw dispatcher entry C _ _ 200 YOw(Yi1 _ _ P G) (YjR _ _)R Valid)200%nat dispatcher _ x entry X(reached_root _ _) (M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
End QdcC.
Module QdcD.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QaO QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Open Scope N_scope.
Import QiX.
Import QdMI.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma YlJ0(Rv:panSem.v 64->Prop)s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Rv v) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->(exists v,FLOOKUP(locals en)key=Some v/\Rv v) ->Yeh C en q b) ->Yeh C s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros M H P Ok Vl Q r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeC _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(Vl _ _ _ _ _ En Bd)])o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Rules.
  Definition small32(l:renv) (e:exp 64):bool:=snd(flat(range l e))<?2^32.
Definition YlJ1(l:renv) (e:exp 64):rng:=match e with|Op asm.Or[a;b;c;d]=>if andb(andb(small32 l a) (small32 l b)) (andb(small32 l c) (small32 l d))then(0,2^32-1)else range l e|_=>range l e end.
Lemma YlJ2(x y:word 64):w2n x<2^32 ->w2n y<2^32 ->w2n(word_or x y)<2^32.
Proof.
intros X Y;unfold word_or;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.Div0.mod_le|exact(lor_below _ _ 32 X Y)].
Qed.
Lemma YlJ3 {F} (s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(YlJ1 l e)v.
Proof.
intros K e v E;pose proof(range_sound s l K e v E)as Old;unfold YlJ1.
destruct e as[| | | | | | | | |op es|op es| | | | |];try exact Old;destruct op;try exact Old.
destruct es as[|a[|b[|c[|d[|? ?]]]]];try exact Old.
destruct(andb _ _)eqn:Sm;[clear Old|exact Old].
apply andb_true_iff in Sm as(S1&S2);apply andb_true_iff in S1 as(Sa&Sb);apply andb_true_iff in S2 as(Sc&Sd).
unfold small32 in Sa,Sb,Sc,Sd;apply N.ltb_lt in Sa,Sb,Sc,Sd.
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
destruct(eval s c)as[z|]eqn:C;[|discriminate E];destruct(eval s d)as[w|]eqn:D;[|discriminate E].
apply(range_sound s l K)in A,B,C,D.
destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;destruct z as[[z]|?|? ?];try discriminate E;destruct w as[[w]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in A,B,C,D;apply flat_inside in A,B,C,D.
unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply N.lt_succ_r;change(N.succ(2^32-1))with(2^32).
repeat(apply YlJ2;[lia|]);vm_compute;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Yzi T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
Definition bound f args x(l:renv):renv:=match T f(List.map(range l)args)with Some(_,ret)=>setr x ret l|None=>rdrop x l end.
Fixpoint trace fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YF p)) (trace fuel(setr x(YlJ1 l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (trace fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YF p)) (plus(call_part f args l) (match args with[e]=>if andb(YeA f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C) (flat_at(rdrop x l)q)else trace fuel(bound f args x l)q|_=>trace fuel(bound f args x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->Yw6 root start f args out.
Hypothesis Xs:YCW root start X.
Theorem trace_ok fuel:forall p l n(s:state 64 F),trace fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yeh C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yeh C s q m).
{ intros q m Qm Rq;destruct(YPl T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YBm C s q m Ok M H B). }
destruct p;cbn[trace]in Q;try exact(Fl _ _ Q Re).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(YlJ3 s l K _ v V)).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yeh C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YGJ root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:trace fuel(bound f args y l)q=Some b ->Yeh C s(DecCall y sh f args q) (YF(DecCall y sh f args q)+(a+b))); [intro Qp;apply(YlJ0 C(fun v=>forall n0 ret,T f(List.map(range l)args)=Some(n0,ret) ->ranged ret v));[exact M|exact H|exact Cal|exact Fo| |]; [intros body ls rt v z En E n0 ret Tq;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];exact(proj2(YGJ root start T Ts _ _ n0 ret _ vs body ls rt s l _ z j Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E ltac:(discriminate)J)v eq_refl) |intros en Step Me He Oth(v&Lk&Rg);refine(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He _);unfold bound;destruct(T f _)as[[n0 ret]|];[|exact(other_locals l y s en K Oth)];intros z c u A V;unfold setr in A;cbn[rassoc]in A;destruct(YdD z y)as[->|Dz]; [injection A as<-;rewrite Lk in V;injection V as<-;exact(Rg n0 ret eq_refl)|exact(other_locals l y s en K Oth z c u A V)]]|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YeA ?f _=_=>destruct(YdD f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply at_grow;[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(YPl T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YBm C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdcD.
Module QdcE.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import Qc6 QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qdbi.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdc8 QdcC QdcD.
Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation top:=(0,2^64-1).
Definition wide_args:list rng:=[top;top;top;(0,1024);top].
Definition min_state:state2:=List.fold_left(take trial_text) [Row 10 "min" [(32,32);top]] (Qa5U.YLE,[]).
Definition modexp_rows(T:rows_fun):rows_fun:=fun f args=>if andb(YeA f(strlit "buffer_read")) (fits args wide_args)then Some(wide_read,top)else if YeA f(strlit "min")then known(fst min_state) (snd min_state)f args else T f args.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Print modexp_short.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Lemma wide_size {F} (s:state 64 F)vs ps body sh:FLOOKUP Yi(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged wide_args vs ->body=Yh guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=1024.
Proof.
intros D Loc Sh Rg;rewrite YlIr in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_buffer_read=body)as E2.
rewrite<-E1 in Loc,Sh;split;[exact(eq_sym E2)|clear D E1 E2].
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|v0[|v1[|v2[|v3[|v4[|v5 vs]]]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? _ R3];inversion_clear R3 as[|? ? ? ? R4 _].
assert(W:exists sz,v3=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 3 l panLang.One)Sh)as Q;cbn in Q;destruct v3 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);exists sz;split;[|destruct R4 as(_&R4);exact R4].
unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Opaque trace digits known fits.
Lemma modexp_rows_hold {F} root(start:state 64 F)T:holds root start T ->holds root start(modexp_rows T).
Proof.
intros Th f args out Q;unfold modexp_rows in Q.
destruct(andb _ _)eqn:Hit.
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(YkeN _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(wide_size s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(YlIO s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- clear Hit;destruct(YeA f(strlit "min"));[|exact(Th f args out Q)].
refine(fine_rows root start(known(fst min_state) (snd min_state))_ f args out Q).
assert(G:good F min_state).
{ unfold min_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarW F)|constructor]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Theorem modexp_short_holds:Ycq lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(trace_ok lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End QdcE.
Module QdcF.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qdbi.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcD.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi guestAst source_work.
  Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yh guestFn_pre_blake2f).
Definition blake_short:N:=Eval vm_compute in match blake_quote with Some n=>n|None=>0 end.
Print blake_short.
Lemma blake_checked:blake_quote=Some blake_short.
Proof. vm_cast_no_check(eq_refl(Some blake_short)). Qed.
Lemma decl_blake:FLOOKUP Yi(strlit "pre_blake2f")=Some([],(Yh guestFn_pre_blake2f,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque trace base_rows.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Theorem blake_short_holds:Ycq lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(trace_ok lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End QdcF.
Module QdcG.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF.
Import QdJK QsF QdIn QaO.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qfc.
  Fixpoint range(l:renv) (e:exp 64):rng:=match e with|panLang.Const c=>(w2n c,w2n c) |Var Local x=>match rassoc x l with Some a=>a|None=>top end|LoadByte _=>(0,255) |Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(fst x=?snd x) (fst y=?snd y)then(N.land(fst x) (fst y),N.land(fst x) (fst y))else(0,N.min(snd x) (snd y)) |Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x) |panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x,snd x*2^snd y)else top|_=>top end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l|_=>l end.
  Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l else learn a x(learn b y l) |_=>l end.
Lemma YlJ4(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))=N.land(w2n x) (w2n y).
Proof.
rewrite !YkSp;f_equal;change(w2n(word_1comp(n2w 0:word 64)))with(N.ones 64);rewrite N.land_ones.
apply N.mod_small;exact(w2n_lt y).
Qed.
Section States.
Context {F:Type}.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as<-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as<-.
pose proof(YkNW b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E; (destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+destruct(N.eqb_spec(fst p) (snd p))as[Pp|_];cbn[andb].
*destruct(N.eqb_spec(fst q) (snd q))as[Pq|_].
{ assert(Ex:w2n x=fst p)by lia;assert(Ey:w2n y=fst q)by lia.
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite(YlJ4 x y),Ex,Ey;lia. }
unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
*unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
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
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
+destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
*replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
*split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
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
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ykd x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
End States.
Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YF p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(price q(setr x(range l e)l)) |Seq a b=>match price a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else match price a(refine e true l),price b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|_=>None end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end|_=>None end.
  Section Sound.
Variable F:Type.
Local Abbreviation row_ok:=(Qfc.row_ok F).
Local Abbreviation rows_ok:=(Qfc.rows_ok T F).
Local Abbreviation loops_ok:=(Qfc.loops_ok X F).
Local Abbreviation meets:=(@Qfc.meets F).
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
destruct(P y)eqn:Q;cbn[rassoc];destruct(YdD x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:YiW n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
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
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YF body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match next l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YF(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YF(While e q))in*.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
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
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-YaW in W;destruct(YaD YF q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YI _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaD YF(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[YkU]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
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
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YF(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QPl.YaIS _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybf x(While e p)Fr s t None E Logic.I). }
all:rewrite YaW in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YF(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
rewrite<-YaW in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaD YF p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]); (destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YF(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YF(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaD YF p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YF(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as<-;open_rc;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?YaW,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km); (destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr]; [first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?YaW,J in W;destruct(YaD YF q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YI _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YF(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite<-YaW in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaD YF q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaD YF p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- unfold Yhk in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YF(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]); (eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold Yhk in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YF(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaD YF p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YI _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.
End QdcG.
Module QdcH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbY QT QN QQ.
Open Scope N_scope.
Import Qb5 QJ Qa6h QaN QU QHK QdW Qfc QdXn QdXp QdXq.
Local Opaque evaluate Yi source_work.
  Definition YlJ5:=strlit "bn254_miller_raw".
Definition YlJ6:list rng:=[top;top;top;top].
Definition YlJ7:renv:=List.combine[strlit "fnum";strlit "fden";strlit "Q";strlit "P"]YlJ6.
Definition YlJ8:=QdcG.price(known YZr YlC7) (loop_price YZr)400(Yh guestFn_bn254_miller_raw)YlJ7.
Definition YlJ9:N:=Eval vm_compute in match YlJ8 with Some o=>rc o|None=>0 end.
Print YlJ9.
Lemma YlJA:match YlJ8 with Some o=>rc o=?YlJ9|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YlJB:row:=(YlJ5,(YlJ6,(YlJ9,top))).
Definition YlJC:list row:=YlJB::YlC7.
Definition YlJD:=match body_price YZr YlJC 6000 Yb3z few_pairs with Some o=>rc o|None=>0 end.
Definition YlJE:N:=Eval vm_compute in YlJD.
Print YlJE.
Lemma YlJF:match body_price YZr YlJC 6000 Yb3z few_pairs with Some o=>rc o=?YlJE|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YZr YlC7 QdcG.price body_price price YlJ9 YlJE.
Lemma YlJG:FLOOKUP Yi YlJ5=Some([(strlit "fnum",One);(strlit "fden",One);(strlit "Q",One);(strlit "P",One)],(Yh guestFn_bn254_miller_raw,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlJH F:row_fine F YlJB.
Proof.
intros ps body sh D s vs M Loc _ Rg r t k E Nt W;unfold YlJB in*;cbn[fst snd]in*;rewrite YlJG in D.
pose proof(f_equal(fun o=>match o with Some(p,_)=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_bn254_miller_raw=body)as E2.
rewrite<-E1 in Loc;rewrite<-E2 in E,W;clear D E1 E2.
pose proof YlJA as C;unfold YlJ8 in C;destruct(QdcG.price _ _ _ _ _)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C.
assert(Kn:knows s YlJ7)by(refine(knows_args F _ YlJ6 vs s _ Rg _ Loc);reflexivity).
pose proof(QdcG.price_sound _ _ 400 F(known_ok F YZr YlC7 YlC6 YlC9) (loop_ok F YZr YlC6)_ s _ o M Kn B r t k E Nt W)as[Lk _].
rewrite<-C;split;[exact Lk|intros v _;apply top_all].
Qed.
Theorem YlJI {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlBe ->Ybr s Yb3z YlJE.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(YdD x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known YZr YlJC 6000 Yb3z few_pairs YlJE s YlC6(List.Forall_cons _(YlJH F)YlC9)YlJF M K).
Qed.
End QdcH.
Module QdcI.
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
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR Qb5 QbY.
Import Qc6 QJ.
Import Qfc FrameIterationWork Qbe.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qa6g Qa6p Qdbi QdXn QdXq.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbY Qap QT QN QQ Qbu.
Open Scope N_scope.
Import Qb5 Qbe QJ QqT Qa6g QTe Qa2u QaN QbQ Qa6o Qa6p QU QHK QdW Qfc QsF Qdc7 QdcD.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi source_work.
  Local Abbreviation few_check_price:=QdcH.YlJE.
Local Abbreviation few_check_work:=QdcH.YlJI.
Definition zero_row:row:=(strlit "memzero",([(0,2^64-1);(0,32)],(36+65*(32/8+7),(0,2^64-1)))).
Lemma zero_row_fine F:row_fine F zero_row.
Proof.
intros ps body sh D s vs M Loc Sh Rg;unfold zero_row in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite YlI3 in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_memzero=body)as E2.
rewrite<-E1 in Loc,Sh;rewrite<-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);destruct R2 as(_&Le);cbn[snd]in Le.
intros r t k E Nt W;split;[|intros v _;apply top_all].
refine(N.le_trans _ _ _(Yhvf s sz M _ _ r t k E Nt W) (short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.
Definition post_quote:=option_map rc(body_price YAd[zero_row]100 YJW[]).
Definition tight_post:N:=Eval vm_compute in match post_quote with Some n=>n|None=>0 end.
Print tight_post.
Lemma post_checked:match body_price YAd[zero_row]100 YJW[]with Some o=>rc o=?tight_post|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Import QdXp.
Local Opaque YZr YlC7 body_price price YAd YaN.
Lemma tight_post_work {F}:@Yb9 F YF YJW tight_post.
Proof. intros s r t k M;exact(body_from_known YAd[zero_row]100 YJW[]tight_post s(@Y2i F) (List.Forall_cons _(zero_row_fine F) (List.Forall_nil _))post_checked M(knows_none F s)r t k). Qed.
Definition tight_wrapper_price:N:=YMD+YF Yxz+few_check_price+tight_post.
Eval vm_compute in tight_wrapper_price.
Theorem tight_wrapper_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->YlBi s ->Ybr s YmG tight_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YF Yxz+(few_check_price+tight_post)).
assert(Suffix:forall u,caller_path Y9j Yxz u YmG s ->mapped u ->Ybr u Yxz suffix).
{ intros u Path Mu.
pose proof(YPy _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3w YJW) (YF Yxz+(few_check_price+tight_post))).
apply(Yb56 _ _ _ _ _ few_check_price tight_post _ Mu).
- intros body ls rt Entry.
destruct(YlBg _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact tight_post_work. }
pose proof(Yb3c _ _ _ _ YMD suffix s r t k checker_cut(@YeF F _ Y2i _ _ prefix_price)ltac:(unfold suffix,YMD,few_check_price;lia)Suffix M E NT W).
unfold tight_wrapper_price,suffix in*;lia.
Qed.
Theorem tight_pairs_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->QdXn.frame_values s ->Ybr s YmG tight_wrapper_price.
Proof. intros R M V;exact(tight_wrapper_work root start s R M(QdXn.YlBo s M V)). Qed.
  Theorem tight_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start YmG s ->mapped s ->QdXn.frame_values s) ->Ycq lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],tight_wrapper_price)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(tight_pairs_work root start s Re M(V s Re M))).
Qed.
End QdcI.
Module QdcJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import QT QQ QN QbY QaA QJ Qe3 QaO Qag Qc6 QcL QfM QdPH QaS Qjf Qcg Qap.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition outs:=(option N*N)%type.
Definition YlJJ(o:outs) (r:option(panSem.result 64)):option N:=match r with None=>fst o|Some _=>Some(snd o)end.
Definition YlJK(n:N) (o:outs):outs:=(option_map(N.add n) (fst o),n+snd o).
Definition YlJL(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.max x y)|Some x,None=>Some x|None,_=>b end.
Definition YlJM(a b:outs):outs:=(YlJL(fst a) (fst b),N.max(snd a) (snd b)).
Definition YlJN(a b:outs):outs:=match fst a with None=>(None,1+snd a)|Some x=>(option_map(fun y=>1+(x+y)) (fst b),1+N.max(snd a) (x+snd b))end.
Definition YlJO(n:N) (h:outs):outs:=(Some(n+match fst h with Some x=>x|None=>0 end),n+snd h).
Definition worst(o:outs):N:=match fst o with Some x=>N.max x(snd o)|None=>snd o end.
  Definition ends(p:prog 64):bool:=match p with panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YlJP {F} p:ends p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->False.
Proof.
destruct p;try discriminate;intros _ s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Section Rate.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Abbreviation owed:=(owed C).
Definition YlJQ(s:state 64 F)p(o:outs):=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->exists n,YlJJ o r=Some n/\k+owed r t<=n+C*room s/\(resumes r=true ->has_heap t).
Definition YMM p o:=forall s,reached root start p s ->mapped s ->has_heap s ->YlJQ s p o.
Local Abbreviation paid:=(YbF C root start).
Lemma YlJR p o:YMM p o ->paid p(worst o).
Proof.
intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(n&Q&X&Y);split;[|exact Y].
unfold worst;destruct r as[r|];cbn[YlJJ]in Q;[injection Q as<-;destruct(fst o);lia|rewrite Q;lia].
Qed.
Lemma YlJS p n:paid p n ->YMM p(Some n,n).
Proof. intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);exists n;split;[destruct r;reflexivity|split;assumption]. Qed.
Lemma YlJT p n:ends p=true ->paid p n ->YMM p(None,n).
Proof.
intros L P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);exists n;split;[|split;assumption].
destruct r as[r|];[reflexivity|exfalso;exact(YlJP p L s t E)].
Qed.
Lemma YlJU p q a b:YMM p a ->YMM q b ->YMM(Seq p q) (YlJN a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(n&N0&X&Y);injection W as<-;cbn[YlJJ]in N0;injection N0 as<-.
destruct a as[[x|]y];cbn[YlJN fst snd]in*.
+exists(1+N.max y(x+snd b));split;[reflexivity|split;[change(1+j+owed(Some z)u<=1+N.max y(x+snd b)+C*room s);lia|exact Y]].
+exists(1+y);split;[reflexivity|split;[change(1+j+owed(Some z)u<=1+y+C*room s);lia|exact Y]].
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(n&N0&X&Y);cbn[YlJJ]in N0;cbn[QcL.owed resumes]in X.
destruct a as[[x|]y];cbn[fst]in N0;[injection N0 as<-|discriminate N0].
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(m&M0&X2&Y2).
injection W as<-;cbn[YlJN fst snd];destruct r as[r|];cbn[YlJJ fst snd]in*.
+injection M0 as<-;eexists;split;[reflexivity|split;[change(1+(j+h)+owed(Some r)t<=1+N.max y(x+snd b)+C*room s);lia|exact Y2]].
+rewrite M0;eexists;split;[reflexivity|split;[change(1+(j+h)+owed None t<=1+(x+m)+C*room s);lia|exact Y2]].
Qed.
Lemma YlJV a b n r:YlJJ a r=Some n ->exists m,YlJJ(YlJM a b)r=Some m/\n<=m.
Proof. destruct a as[[x|]y],b as[[u|]v],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJW a b n r:YlJJ b r=Some n ->exists m,YlJJ(YlJM a b)r=Some m/\n<=m.
Proof. destruct a as[[x|]y],b as[[u|]v],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJX n o r m:YlJJ o r=Some m ->YlJJ(YlJK n o)r=Some(n+m).
Proof. destruct o as[[x|]y],r;cbn;intro E;try discriminate E;injection E as<-;reflexivity. Qed.
Local Ltac stuck:=eexists;split;[reflexivity|split;[cbn[QcL.owed resumes YlJK snd];lia|discriminate]].
Lemma YlJY e p q a b:YMM p a ->YMM q b ->YMM(If e p q) (YlJK(YF(If e p q)) (YlJM a b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;stuck].
rewrite<-?YaW in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaD YF q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H _ _ _ E Nt J)as(n&N0&X&Y);destruct(YlJW a b n r N0)as(m&M0&Le).
exists(YF(If e p q)+m);split;[exact(YlJX _ _ _ _ M0)|split;[lia|exact Y]].
- destruct(YaD YF p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H _ _ _ E Nt J)as(n&N0&X&Y);destruct(YlJV a b n r N0)as(m&M0&Le).
exists(YF(If e p q)+m);split;[exact(YlJX _ _ _ _ M0)|split;[lia|exact Y]].
Qed.
Lemma YlJZ key sh e q o:YMM q o ->YMM(Dec key sh e q) (YlJK(YF(Dec key sh e q))o).
Proof.
intros Q s Re M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;stuck].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;stuck].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o1 z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o1 z j B Nt J)as(n&N0&P&G).
change(room(set_var key v s))with(room s)in P.
exists(YF(Dec key sh e q)+n);split;[exact(YlJX _ _ _ _ N0)|split;[change(YF(Dec key sh e q)+j+owed o1 z<=YF(Dec key sh e q)+n+C*room s);lia|exact G]].
Qed.
Lemma YlJa key sh f args q a o: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->paid body a) ->YMM q o ->YMM(DecCall key sh f args q) (YlJK(YF(DecCall key sh f args q)+a)o).
Proof.
intros P Q s Re M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;stuck].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;stuck].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o1 z]eqn:B.
assert(Good:o1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o1 as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[QcL.owed resumes]in X;try solve[injection W as<-;injection E as<- <-;eexists;split;[reflexivity|split;[cbn[QcL.owed resumes YlJK snd];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;stuck].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(n&N0&X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;eexists;split;[exact(YlJX _ _ _ _ N0)|split;[lazymatch goal with|-context[QcL.owed C o2 ?w]=>change(owed o2 w)with(owed o2 y)end;nia|exact Y2]].
Qed.
  Lemma YlJb n h r:exists m,YlJJ(YlJO n h)r=Some m/\n<=m.
Proof. destruct r;cbn;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJc n h r m:YlJJ h r=Some m ->exists x,YlJJ(YlJO n h)r=Some x/\n+m<=x.
Proof. destruct h as[[a|]b],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlJd kind f args a h: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->paid body a) ->Yg2(panLang.Call kind f args)=true -> (forall dst tag key p,kind=Some(dst,Some(tag,(key,p))) ->YMM p h) ->YMM(panLang.Call kind f args) (YlJO(YF(panLang.Call kind f args)+a)h).
Proof.
intros P Pure Hd s Re M H r t k E good W.
assert(Reduce:(exists dst tag key p x(u:state 64 F)j i,kind=Some(dst,Some(tag,(key,p))) /\reached p x p x/\True/\ evaluate(p,x)=(r,t) /\source_work YF p x=Some i/\reached root start p x/\mapped x/\has_heap x/\ k=YF(panLang.Call kind f args)+(j+i) /\j+C*room x<=a+C*room s) \/ (k+owed r t<=YF(panLang.Call kind f args)+a+C*room s/\(resumes r=true ->has_heap t))).
2:{ destruct Reduce as[(dst&tag&key&p&x&u&j&i&Kd&_&_&Ev&Wk&Rx&Mx&Hx& -> &Le)|(X&Y)].
- destruct(Hd _ _ _ _ Kd x Rx Mx Hx r t i Ev good Wk)as(m&M0&X&Y).
destruct(YlJc(YF(panLang.Call kind f args)+a)h r m M0)as(y&Y0&Ly);exists y;split;[exact Y0|split;[lia|exact Y]].
- destruct(YlJb(YF(panLang.Call kind f args)+a)h r)as(y&Y0&Ly);exists y;split;[exact Y0|split;[lia|exact Y]]. }
destruct kind as[[dst[[tag[key p]]|]]|].
2,3:right;refine(eq_rect _(fun v=>k+owed r t<=v+C*room s/\_) (paid_call C root start _ f args a 0 P Pure _ s Re M H r t k E good W)_ _);[intros;discriminate|lia].
pose proof E as E0;pose proof W as W0.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
  destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|right;injection W as<-;injection E as<- <-;split;[cbn[QcL.owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|right;injection W as<-;injection E as<- <-;split;[cbn[QcL.owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run _ f args s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[QcL.owed resumes]in X;try solve[right;injection W as<-;injection E as<- <-;split;[cbn[QcL.owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- right;assert(W1:Some(YF(panLang.Call(Some(dst,Some(tag,(key,p))))f args)+(j+0))=Some k)by exact W;rewrite N.add_0_r in W1;injection W1 as<-;clear W W0.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[QcL.owed resumes];lia|discriminate]|].
destruct dst as[[kd name]|];[|injection E as<- <-;split;[cbn[QcL.owed resumes];change(room(set_locals(locals s)z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[QcL.owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[lazymatch goal with|- ?l+_<= ?w=>change(l+C*room z<=w)end;nia|intros _;exists low;exact Al].
+assert(Ne:name<>strlit "heap_ptr").
{ unfold Yg2 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayy]in D;apply bool_decide_spec in D;congruence. }
destruct(YkUl low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[QcL.owed C _ ?u]=>assert(Au:YaK(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (name,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkUm _ u Au)as Ru end.
split;[cbn[QcL.owed resumes];nia|intros _;eexists;exact Au].
- destruct(bool_decide(eid=tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|right;injection W as<-;injection E as<- <-;split;[cbn[QcL.owed resumes];change(room(empty_locals z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|right;injection W as<-;injection E as<- <-;split;[cbn[QcL.owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|right;injection W as<-;injection E as<- <-;split;[cbn[QcL.owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?YaW in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(YaD YF p entry)as[i Hw];left;exists dst,eid,key,p,entry,entry,j,i;split;[reflexivity|split;[apply reached_root|split;[exact Logic.I|split;[exact E|split;[exact Hw|split;[exact(reached_child _ _ _ _ _ _ Re(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))|split;[exact Mz|split;[exact(Y eq_refl)|split;[|change(room entry)with(room z);lia]]]]]]]]];change(source_work YF p entry)with(source_work YF p entry)in W;rewrite Hw in W;injection W as<-;reflexivity end.
Qed.
End Rate.
  Section Quote.
Variables(plain:prog 64->option N) (prices rate:mlstring->option N).
Definition YlJe p:option outs:=match QdPH.row_quote plain prices rate 400%nat p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Definition lift2(g:outs->outs->outs)a b:=match a,b with Some x,Some y=>Some(g x y)|_,_=>None end.
Fixpoint exit_quote(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlJN(exit_quote a) (exit_quote b) |If _ a b=>option_map(YlJK(YF p)) (lift2 YlJM(exit_quote a) (exit_quote b)) |Dec _ _ _ b=>option_map(YlJK(YF p)) (exit_quote b) |DecCall _ _ f _ b=>match YkUq prices rate f with Some n=>option_map(YlJK(YF p+n)) (exit_quote b)|None=>YlJe p end|panLang.Call(Some(_,Some(_,(_,h))))f _=>if Yg2 p then match YkUq prices rate f,exit_quote h with Some n,Some o=>Some(YlJO(YF p+n)o)|_,_=>None end else None|_=>YlJe p end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNA:forall p n,plain p=Some n ->Yb0 root start p n.
Hypothesis YIA:Yik root start prices.
Hypothesis rate_ok:Ycu C root start rate.
Lemma YlJf p o:YlJe p=Some o ->YMM C root start p o.
Proof.
unfold YlJe;destruct(QdPH.row_quote _ _ _ _ p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
pose proof(QdPH.row_quote_ok plain prices rate C root start YNA YIA rate_ok _ p n Q)as P.
destruct(ends p)eqn:L;[exact(YlJT C root start p n L P)|exact(YlJS C root start p n P)].
Qed.
Theorem YlJg:forall p o,exit_quote p=Some o ->YMM C root start p o.
Proof.
fix rec 1;intros p o Q;destruct p;try exact(YlJf _ _ Q);cbn[exit_quote]in Q.
- destruct(exit_quote p)as[a|]eqn:Qa;[|discriminate Q];injection Q as<-;exact(YlJZ C _ _ _ _ _ _ _(rec _ _ Qa)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJU C _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJY C _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct o0 as[[dst[[tag[key h]]|]]|];try exact(YlJf _ _ Q).
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
destruct(YkUq prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(exit_quote h)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
refine(YlJd C _ _ _ _ _ _ _(YZa C prices rate root start YIA rate_ok _ _ Qa)Pure _);intros d tg ky p0 E;injection E as<- <- <- <-;exact(rec _ _ Qb).
- destruct(YkUq prices rate _)as[n|]eqn:Qa;[|exact(YlJf _ _ Q)].
destruct(exit_quote p)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJa C _ _ _ _ _ _ _ _ _(YZa C prices rate root start YIA rate_ok _ _ Qa) (rec _ _ Qb)).
Qed.
Definition exit_price p:=option_map worst(exit_quote p).
Theorem YlJh p n:exit_price p=Some n ->YbF C root start p n.
Proof. unfold exit_price;destruct(exit_quote p)as[o|]eqn:Q;[|discriminate];intro E;injection E as<-;exact(YlJR C root start p o(YlJg p o Q)). Qed.
End Quote.
End QdcJ.
Module QdcK.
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
Import Qgr QlF QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qa6g Qa6p QdMG Qdbi QdXn.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],QdcI.tight_wrapper_price)).
Import QdcJ.
Definition rates:=few_row::(strlit "pre_modexp",([],QdcE.modexp_short))::(strlit "pre_blake2f",([],QdcF.blake_short))::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlJN(choose a) (choose b) |If _ a b=>option_map(YlJK(YF p)) (lift2 YlJM(choose a) (choose b)) |_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition few_pre:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Print few_pre.
Lemma checked:quote=Some few_pre.
Proof. vm_cast_no_check(eq_refl(Some few_pre)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Definition pairs_funded:Prop:=blue_funded root start/\ forall s,reached root start YmG s ->mapped s ->frame_values s.
Lemma atom_ok:List.Forall(Ycq lean_rate root start)rates ->forall p o,atom p=Some o ->YMM lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
assert(P:YbF lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(YlJT lean_rate root start p n L P)|exact(YlJS lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(Ycq lean_rate root start)rates ->forall p o,choose p=Some o ->YMM lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJU lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJY lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem few_precompile_paid:pairs_funded ->YbF lean_rate root start run_body few_pre.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite<-Q;refine(YlJR lean_rate root start _ _(choose_ok _ _ _ E)).
unfold rates;constructor;[exact(QdcI.tight_pair_holds root start V)|].
constructor;[exact(QdcE.modexp_short_holds root start Given)|].
constructor;[exact(QdcF.blake_short_holds root start Given)|].
exact(grown_hold root start Given B).
Qed.
End Prices.
Print few_pre.
End QdcK.
Module QdcL.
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
Import Qg1 QaA Qap QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN Qap QaA Qa6 QuP QbY Qab.
Import QMN QM0.
Import QBj Qdbm QdW Qf5 QcL QJl Qdbi Qq0 Qdbn.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QN Qbu QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qbu Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL.
Import QI3 Qfg QOK Qdbi Qdbs Qdbm.
Import Qdbn QO8 Qvd Qii QnI.
Import Base.
Import Qbu Qap QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr Qdbv.
Import Qdbw.
Import Qdbv Q0L Q0S Q2B Q2K Qdby.
Import Qkr Qdby Qdbi.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition count_new:N:=Eval vm_compute in QdZV.count_steps QsF.Yhb.
Definition item_new:N:=Eval vm_compute in Qdbx.item_cost.
Definition fully_new:N:=Eval vm_compute in Qdbx.decode_cost.
Definition lookup_new:N:=Eval vm_compute in Q87.trie_lookup_price.
  Definition leaf_new:N:=QdZU.leaf_steps.
Lemma leaf_new_price F:@Yb9 F YF(Yh guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdZU.YlEM F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Definition more_extras:=List.app extras decoder_rows.
Definition exit_given:=List.app more_extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
  Definition fast_fee_of:=match grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:Yei(grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbU:=(strlit "ws_get_account_optional",([top],fast_fee)).
Eval vm_compute in(leaf_new,fast_fee).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(Ya9 root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(Yeq root start "ws_account_leaf" _ leaf_new _(YdP _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(Yeq root start "trie_lookup" _ lookup_new _(YdP _ _ _ _(Q87.trie_lookup_work F)));vm_compute;reflexivity.
- refine(Yeq root start "rlp_list_count" _ count_new _(YdP _ _ _ _(Qdbx.count_price F)));vm_compute;reflexivity.
- refine(Yeq root start "rlp_item" _ item_new _(YdP _ _ _ _(Qdbx.item_price F)));vm_compute;reflexivity.
- refine(Yeq root start "rlp_decode_fully" _ fully_new _(YdP _ _ _ _(Qdbx.decode_price F)));vm_compute;reflexivity.
Qed.
Lemma more_given:List.Forall(Ya9 root start)extras ->List.Forall(Ya9 root start)more_extras.
Proof. intro G;unfold more_extras;apply List.Forall_app;split;[exact G|exact decoder_given]. Qed.
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Lemma ws_holds:Ycq lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start)100%nat _[]_ s(YeG _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
End Rows.
End QdcL.
Module QdcM.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP Qbd QbY Qab.
Import QMm Qu4 QtJ.
Import QdW Qf5 QcL QDP QGX QJl Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ Qbd FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL QfM Ql7.
Import QtJ QGY QI3 Qfg QfM Qu4 QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN Qdbv.
Import Qdbw.
Import Qdbv Q0L Q0S Q2B Q2K Qdby.
Import Qkr QmN QAb Qdby.
Import Qdbi QdcK QdcL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition later_names:=List.filter(fun a=>negb(YeA(fst a) (strlit "decode_witness_to_mpt")))late_names.
Definition to_row:YbU:=(Qdc0.to_name,([top;top],Qdc0.to_fee)).
Definition few_paid T X:=Yff lean_rate T X 200 late_names(ws_row::Yff lean_rate T X 200 tab_names[Yeu few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Lemma few_paid_hold:List.Forall(Ycq lean_rate root start) (few_paid(op_rows more_extras)op_loops).
Proof.
unfold few_paid;apply Ynw;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply Ynw;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names(to_row::ws_row::YgQ lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 YOw(low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 YFc(low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 YNm(low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Lemma low_base_hold P:List.Forall(Ya9 root start)P ->List.Forall(Ybx lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(Qdc0.decode_alive root start Hot)|constructor;[exact(YH1 _ _ _ _(ws_holds root start Given))|]]].
apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YH1 _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Ybx lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Ybx lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End QdcM.
Module QnM.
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
Import Qez QcQ Qat QT QU QQ Qod QQb QjH QJ QgS Qab QnN QaL QN QaT.
Import words alignment.
Import list.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 QaL Qau Qkr QmN Qo9 QaK Qae QTw Q9s QWX QW2 Qbk QbA QAb Qnr QiX Qfc.
Import SourceSemantics.
Import Qad QdP Qak QwM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Read.
Context {F:Type}.
Variable C:N.
Hypothesis Rate:12<=C.
Variables(root:prog 64)(start:state 64 F).
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first key:word 64.
Definition marks(stage:option bool)(x:state 64 F):Prop:=Yam x bs pl rows n bo arr tx log builder msg fence first/\ match stage with Some b=>account_key_phase b x tx key \/Yfr x tx 8 20 key|None=>True end/\Ya x(strlit "addr")key.
Lemma marks_frame i(s t:state 64 F):marks i s ->Yl t=Yl s ->Ya t(strlit "addr")key ->marks i t.
Proof.
intros(R&K&_)E A;split;[exact(Ycr s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[|exact A].
destruct i as[b|];[|exact I].
destruct K as[K|K];[left;exact(Q9s.account_key_phase_frame b s t tx key E K)|right;exact(YoG s t tx 8 20 key E K)].
Qed.
  Definition YlJi(s:state 64 F)base off:Prop:=exists hp row,Yn s hp/\w2n hp<=w2n Yy/\Yao s base off(Yq row) /\Ybj s hp row.
Lemma YlJj(s:state 64 F):Yam s bs pl rows n bo arr tx log builder msg fence first ->YlJi s tx 8/\YlJi s bs 72.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
split.
- destruct(Ybo _ _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybo _ _ _ _ YaJ Block ltac:(apply List.in_or_app;right;now left))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Definition mark_at(nm:string)off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[YcPd(strlit nm)off;Var Local(strlit "addr");panLang.Const(n2w 1)].
Lemma mark_alive nm base off(s:state 64 F):FLOOKUP(globals s)(strlit nm)=Some(ValWord base) ->YlJi s base off ->Ya s(strlit "addr")key ->mapped s ->has_heap s ->YcR C s(mark_at nm off) (YF(mark_at nm off)+(Yo2+0)).
Proof.
intros G(hp&row&Ptr&Lim&Slot&Ready)A M H.
apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt(vs&Args&L&Z).
pose proof(Y8r s(strlit nm)base off _ G Slot)as Loaded.
cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args.
change(eval s(panLang.Const(n2w 1)))with(Some(ValWord(n2w 1:word 64)))in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(Ykbq C en hp row(Word(n2w 1))Rate _ H _);[|reflexivity].
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yzp s en hp row E Ready).
Qed.
Variables(T:mlstring ->list rng ->option(N*rng))(X:renv ->exp 64 ->prog 64 ->option N)(P R:list YbU).
Hypothesis Ts:forall f args out,T f args=Some out ->Yw6 root start f args out.
Hypothesis Xs:YCW root start X.
Hypothesis Ps:List.Forall(Ycq C root start)P.
Hypothesis Rs:List.Forall(Ybx C root start)R.
Lemma walk_alive p j(s:state 64 F):lwalk C T X P R 200[]p=Some j ->reached root start p s ->mapped s ->has_heap s ->YcR C s p j.
Proof. intros Q Re M H;exact(lwalk_ok C T X P R root start Ts Xs Ps Rs 200%nat p[]j s Q Re M H(knows_none F s)). Qed.
Lemma YlJk i(s:state 64 F):marks i s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx).
Proof. intros((hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts0&_) &_);exact(conj Bs Ts0). Qed.
  Definition Y2q(d:bool):word 64:=if d then tx else bs.
Definition Y4q(d:bool):=if d then "ts" else "bs".
Definition YrF(d:bool):list(exp 64):=[YcPd(strlit(Y4q d))16;Var Local(strlit "addr")].
Lemma YlJl(d:bool) (s:state 64 F):Yam s bs pl rows n bo arr tx log builder msg fence first ->YlJi s(Y2q d)16.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
destruct d;cbn[Y2q].
- destruct(Ybo _ _ _ _(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybo _ _ _ _(Build_record_table 16 20 24 128)Block ltac:(apply List.in_or_app;left;unfold block_rows;cbn[List.In];auto 8))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Local Abbreviation get_fee:=QdUn.get_60.
Lemma YlJm i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->reached root start q en ->mapped en ->has_heap en ->YcR C en q b) ->YcR C s(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)(YF(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply Yxy;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlJl d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(Y4q d))=Some(ValWord(Y2q d)))by(destruct(YlJk i s K);destruct d;assumption).
pose proof(Y8r s(strlit(Y4q d)) (Y2q d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold YrF in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(QdUn.YW0 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yzp s en hp row E Ready).
- intros en Cr Me He Keep;refine(Q en _(reached_child _ _ _ _ _ _ At Cr)Me He).
assert(A:Ya en(strlit "addr")key)by(unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K))).
refine(marks_frame i s en K _ A).
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(YwX st u v(proj1 M)E)end.
Qed.
Lemma skip_none e r(s u:state 64 F):evaluate(If e(panLang.Return r)panLang.Skip,s)=(None,u) ->u=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|congruence].
destruct(eval s r);[destruct(_<=?_)in E|];discriminate E.
Qed.
Definition after(b:bool):option bool:=if b then Some false else None.
Lemma YlJn b(s u:state 64 F):marks(Some b)s ->mapped s ->evaluate(mark_at "ts" 8,s)=(None,u) ->marks(after b)u.
Proof.
intros(Rm&K&A)M E;change(mark_at "ts" 8)with(Yd5 8 "addr")in E.
pose proof(YED s u key A E)as Au.
destruct K as[K|K].
- destruct(Q9s.account_mark_step b s u bs pl rows n bo arr tx log builder msg fence first key Rm K M A E)as(Ru&Next).
exact(conj Ru(conj(match b as b0 return(b0=true ->account_key_phase false u tx key) ->match after b0 with Some b1=>account_key_phase b1 u tx key \/Yfr u tx 8 20 key|None=>True end with true=>fun N0=>or_introl(N0 eq_refl)|false=>fun _=>I end Next)Au)).
- destruct(Yg77 s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Rm K A E)as(Ru&Ku).
exact(conj Ru(conj(match b as b0 return match after b0 with Some b1=>account_key_phase b1 u tx key \/Yfr u tx 8 20 key|None=>True end with true=>or_intror Ku|false=>I end)Au)).
Qed.
Definition mark_fee:N:=YF(mark_at "ts" 8)+(Yo2+0).
Lemma YlJo i(s:state 64 F):marks i s ->mapped s ->has_heap s ->YcR C s(mark_at "ts" 8)mark_fee.
Proof. intros K M H;exact(mark_alive "ts" tx 8 s(proj2(YlJk i s K))(proj1(YlJj s(proj1 K)))(proj2(proj2 K))M H). Qed.
  Definition YlJp:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition record_body:prog 64:=Seq(mark_at "bs" 72)YlJp.
Definition record_call:prog 64:=panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")].
Variable zero_fee:N.
Hypothesis Zero:lwalk C T X P R 200[]YlJp=Some zero_fee.
Definition record_fee:N:=YF record_call+(1+(YF(mark_at "bs" 72)+(Yo2+0)+zero_fee)+0).
Lemma one_argument f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros D M A(vs&Args&L&_);cbn[OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite D in L;destruct body0 as[b0 sh0];destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma YlJq i(s:state 64 F):marks i s ->reached root start record_call s ->mapped s ->has_heap s ->YcR C s record_call record_fee.
Proof.
intros K At M H;apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt En.
destruct(one_argument(strlit "record_pre_state_read") (record_body,One)s body ls rt ltac:(vm_compute;reflexivity)M(proj2(proj2 K))En)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ En))as Rb;cbn[fst]in Eb;subst body.
set(en:=set_locals ls(dec_clock s))in*.
assert(Kn:marks i en)by exact(marks_frame i s en K eq_refl A).
apply Ykc;[exact(mark_alive "bs" bs 72 en(proj1(YlJk i en Kn))(proj2(YlJj en(proj1 Kn)))A M H)|].
intros u E Hu;exact(walk_alive _ _ u Zero(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)Hu).
Qed.
  Definition Yz0:prog 64:=match Yh guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition block_index:list(exp 64):=match Yh guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition YlJr:list(exp 64):=match Yh guestFn_get_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition pair_shape:shape:=Comb[One;One].
Definition Yhj:prog 64:=DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition YlJs:prog 64:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition pre_program:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index(Seq Yz0(Seq record_call Yhj))).
Definition YlJt:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")YlJr(Seq Yz0 YlJs)).
Example read_shapes:pre_program=Yh guestFn_get_pre_state_account_optional/\YlJt=Yh guestFn_get_account_optional/\ block_index=YrF false/\YlJr=YrF true/\exists e r,Yz0=If e(panLang.Return r)panLang.Skip.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|do 2 eexists;reflexivity]]]]. Qed.
Variables test_fee witness_fee back_fee:N.
Hypothesis Test:lwalk C T X P R 200[]Yz0=Some test_fee.
Hypothesis Witness:lwalk C T X P R 200[]Yhj=Some witness_fee.
Hypothesis Back:lwalk C T X P R 200[] (panLang.Return(Var Local(strlit "a")))=Some back_fee.
Definition pre_fee:N:=1+(mark_fee+(YF(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index panLang.Skip)+(get_fee+(1+(test_fee+(1+(record_fee+witness_fee))))))).
Definition YpP:N:=1+(mark_fee+(YF(DecCall(strlit "w")pair_shape(strlit "htab_get")YlJr panLang.Skip)+(get_fee+(1+(test_fee+(YF YlJs+(pre_fee+back_fee))))))).
Lemma YlJu i d q b(s:state 64 F):marks(Some i)s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d) (Seq Yz0 q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->reached root start q en ->mapped en ->has_heap en ->YcR C en q b) ->YcR C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d) (Seq Yz0 q))) (1+(mark_fee+(YF(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K At M H Q;apply Ykc;[exact(YlJo _ s K M H)|].
intros u E Hu;pose proof(YlJn i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
refine(YlJm(after i)pair_shape d(Seq Yz0 q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Ae Me He;apply Ykc;[exact(walk_alive _ _ en Test(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Theorem YlJv(s:state 64 F):marks(Some false)s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->YcR C s(Yh guestFn_get_pre_state_account_optional)pre_fee.
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K At M H;unfold pre_program in*;rewrite Rg in*.
refine(YlJu false false(Seq record_call Yhj)_ s K At M H _).
intros en Ke Ae Me He;apply Ykc;[exact(YlJq None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros u E Hu;exact(walk_alive _ _ u Witness(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu).
Qed.
Theorem YlJw(s:state 64 F):marks(Some true)s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->YcR C s(Yh guestFn_get_account_optional)YpP.
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K At M H;unfold YlJt in*;rewrite Rg in*.
refine(YlJu true true YlJs _ s K At M H _).
intros en Ke Ae Me He;apply Yxy;[exact Me| |].
- intros body ls rt Enter.
destruct(one_argument(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(YlJv _(marks_frame(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive _ _ z Back(reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
End QnM.
Module Qim.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qvg QQ Qac Qab Qaj Qaf QJ QN Qdm Qae Qbs Qak Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagf QT QD4 QU QbMZ Q62 QaE QaN QQ Qa9 Qac QdH Qaj Q4M Qaf Qaq QJ QbD QY QN Qdm Qay Qbx Qak.
Import Qbl3 QbMX QajG Qbs Qae Qad QcK QfH.
Import alignment.
Import Qab QS4 QcVR QY9 QOR Qda.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QjC Qbl1 Qbl2 QBK Qbfi QTd Qyx QbZK QE2 Qb3 Q0u Qbl4 QFw QFh Qat QT QD4 QU Qan Qah Qvg Qni QaE Qgy QQ QbO Qa9 QfH Qt5 Qod Qac Qai Qaf QJ Qb0 QmG QTr QcVS QnN QY QN Qdm QG Ql9 QcIh Qay Qbx Qae Qak QEJ QbMY Q2A QIH QJd QdH QcK QW5 QHl QhM QIx QCK Q1d QHx Qjl QIX Q9s Q4M QbMd QbD Qav QnM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition YlJx {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e.
Definition Ytv {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->YlJx e.
Definition read_mark(p:prog 64):bool:=Ylo p optional.
Theorem YlJy {F} names allow root(s:state 64 F):forallb(YtM names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ytv b(set_locals ls(dec_clock x))) ->Ytv root s.
Proof.
intros Closed Ok C All e At.
destruct(YoH names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YN p getting args ->YcQ move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->Y2E site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(Ydac en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydb7 en pre R M Init Same Read At)as Before.
destruct(Ydb8 en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0156.QCK.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0156.QCK.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfsg u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTZ u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0156.QCK.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0156.QCK.move_writer_decls))L)as ->.
exact(Commit _ y v(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlJz input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya5 start ws ->YsA log L item ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yh9 en bs tx msg fence first sender) -> (YcL bs recipient \/Yh9 en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ytv move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycc en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->Y2E site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yji en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ycg en x y bs tx Snap(Y0s x y bs tx(f_equal fst Same)Domain Byte))].
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yuh x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ycg en x y bs tx Snap(Y9S x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yh9 z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(Y9Q input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhrI input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfm z bs key \/Yfr z tx 8 20 key/\Yfr z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yec z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q0u.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygl z bs tx key Ix Look).
- right;exact(Ygs6 z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ycg en z y bs tx(Yd3 en x z bs tx eq_refl Snap) (Y3n input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiQv input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiUC input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ynz en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/Yh9 u bs tx msg fence first key)).
{ destruct(YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:YoB tx key \/Yh9 u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgxI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUB bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ycg en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(YftE en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yji en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(_&Tables&Word).
pose proof(Yeg caller e bs pl rows n bo arr tx log builder msg fence first ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)Tables)as Te.
assert(Oe:Ycc en e bs tx msg fence first).
{ intros X V;exact(Ya3 caller e _ _ _ _ _ ltac:(subst e;reflexivity)X(Word X V)). }
assert(Case:exists key,Ya e(strlit "addr")key/\ (YcL bs key \/Yh9 e bs tx msg fence first key)).
{ destruct(YftK en e sender recipient(proj1 M)At Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YoM en e _ _ _ _ _ _ Oe K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YoM en e _ _ _ _ _ _ Oe K)]. }
destruct Case as(key&A&Safe);pose proof Te as(Rm&Ix&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;split;[exact Rm|split;[|exact A]].
destruct Safe as[Sep|NewKey].
- assert(Look:Yec e bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q0u.transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Ygl e bs tx key Ix Look)).
- right;exact(proj1(Ygs6 e bs tx msg fence first key NewKey Ix)).
Qed.
End Move.
End Qim.
Module QdcN.
Import lemmas.
Import asm.
Import HostMemory.
Import QdU QmG QFC.
Import SiteTracker Qab QrB QpX Qdu Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QBK QKx Qb3 QFw Qgf QeB Qat QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QQ QbO Qa9 Qac Qai Qbn Qdh QdD Qzj Qaf QsM QJ Qb0 QHx QY QN Qar Qdm QG Qay Qbx QlU Qkf Qau Qtk Ql9 Qjz QJJ Qra QIx QhM QCK QIX Qjl QOu Qav QnM Qim.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qav.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(YtM[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qav.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->Ytv prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(YlJy[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Yhqw en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Ydh cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya5 start ws ->Step en ->late_run lower prologue en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yh9 en bs tx anchor fence first sender) -> (YcL bs recipient \/Yh9 en bs tx anchor fence first recipient) ->Ytv prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good QdE.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(YlJy[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YJ _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/Yh9 en block tx anchor fence first key ->YcL block key \/Yh9 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YoM en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:Ydh cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yvv cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YsA j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(YlJz input ctxt s0 k ws item inner m lower buf address(Yrz tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End QdcN.
Module Qu2.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu Qav QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah QQ Qac QyU Qai QJ Qab QBa QY QN Qdm QG Qae Qba Qra QHl QIx QN2 QMD Qag Qch QcK QxH Qb3 QEF Qaf Qhg QAI Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas Qjz QbO.
Import Qw0 QOc QOu QhM Qjl QCL Qav QnM Qim QdcN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaG read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ytv b(set_locals ls(dec_clock x))) ->Ytv root s.
Proof.
intros C O All e At.
destruct(Ykq read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->Ytv prologue p) ->Ytv Yia entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->Ytv prologue p) ->Ytv Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiO z m ->Ytv Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(YfzB p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yj in*;rewrite Upper;[exact Flag|rewrite Yo by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Ytv Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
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
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YHm _ _ _ _ _ _ _(YgU z p _ _ _ _ _ sender Pass Sender)) (YHm _ _ _ _ _ _ _(YgU z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qu2.
Module Qxg.
Import byte.
Import QmG QFC QrB QpX Qdu Qav QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QT QU QOI Qao Qni QJ Qab QN QG QIx QMD QcK QxH QjZ Qkz.
Import SiteTracker Qpv QbO.
Import QOu QCL Qav QnM QdcN QNl QjC Qra Qjl Qu2 Qim.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Lemma YlK0 {F} bs pl rows n bo arr tx log builder msg fence first key(e:state 64 F):marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e ->YlJx e.
Proof. intro M;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact M. Qed.
Lemma YlK1(e:state 64 HostMemory.HostMemory):Yi3B e ->YlJx e.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&Rm&Ix&A&Look).
refine(YlK0 bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj(or_introl _)A))).
exact(proj1(Ygl e bs tx key Ix Look)).
Qed.
Lemma YlK2 {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->YlJx s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\YlJx(set_locals ls(dec_clock s)).
Proof.
intros C D(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K) (vs&Args&L&_).
pose proof(proj2(proj2 K))as A;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
apply(YlK0 bs pl rows n bo arr tx log builder msg fence first key).
refine(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some true)s(set_locals _(dec_clock s))K _ _);reflexivity.
Qed.
Lemma YlK3 {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->YlJx z ->Ytv body0 z) ->YlJx e ->Ytv(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(YlK2 e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaS _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem YlK4 {F}(e:state 64 F):code e=Yi ->YlJx e ->Ytv optional e.
Proof.
intros C R u At;rewrite(proj2(Ypx(Yob optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlK5 {F}(e:state 64 F):code e=Yi ->YlJx e ->Ytv(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(YlK3 _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>YlK4 z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlK6 {F}(e:state 64 F):code e=Yi ->YlJx e ->Ytv(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(YlK3 _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>YlK4 z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_ready {F}(e:state 64 F):code e=Yi ->YlJx e ->Ytv(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(YlK3 _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>YlK5 z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlK7 {F}(e:state 64 F):code e=Yi ->YlJx e ->Ytv(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(YlK3 _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_ready z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
End Qxg.
Module QP0.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QjC QgW QaG Qgy Q1E QmG Q3k QnN Q3r Q4I.
Import QLX Qtj Qaf Q3Z Q3Y Q3q Qav QAE QWy Q1S Q1m Q23 QZm QLi Q3N Q5b QQx Qha Qaj QaT Q4C QUg QGb Qtk QUX QQh QbZ Qud Qa6 QlU Qkf Qau QLm Qb3 Qb1 QT QU QaF QfE QbI Qqe QbO QbF Qac Qai Qeq Qab Q1F QmM Q4S QfL QY QaL QhX Qas Qat QYz Qaa Qao QQ Qaq QJ QAC Qpv QN QG Qak Qad QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Import QQW Qw0 Qbp QaN SiteTracker QNl QRG Qu2 Qim Qxg Q1D Q0Q QVb QdU QX4 QNU Q0u Ql9 QOQ QGP QDV Qzr Qwd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlK8 mark(p target:prog 64):prefix_target mark[]p=Some target ->forall(s:S)c x f args,lreach p s c x ->YN c f args -> (exists c',reached(before_mark mark p)s c' x/\YN c' f args/\ (c'=c \/exists k sh q,c=DecCall k sh f args q/\c'=DecCall k sh f args(before_mark mark q))) \/exists v,lreach target v c x.
Proof.
revert target;induction p;intros tg T st c x fn xs L Here;cbn[prefix_target]in T;cbn[before_mark];match type of T with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection T as<-;right;exists st;exact L];try discriminate T.
- destruct(YZs _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
cbn[existsb]in T;inversion E;subst.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yur _ _ _ _(l_dec _ _ _ _ _ _ Ev eq_refl)))R).
- destruct(_&&_)%bool in T;[|discriminate T].
destruct(YZs _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
inversion E;subst.
+left;exists c;split;[|split;[exact Here|now left]].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yur _ _ _ _(l_seql _ _ _))) (Yaa _ _ _ _ Later)).
+match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yur _ _ _ _(l_seqr _ _ _ _ Ev)))R).
- destruct(YZs _ _ _ _ L)as[(-> & ->)|(a&v&E&Later)].
+destruct Here as(<- & <-);left;eexists;split;[apply reached_root|split;[split;reflexivity|right;do 3 eexists;split;reflexivity]].
+cbn[existsb]in T;inversion E;subst.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yur _ _ _ _ _))R).
eapply l_cont;eassumption||reflexivity.
Qed.
Definition YTg:list funname:=[strlit "get_account";strlit "is_account_alive";strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation small_call:=(Yl9 YTg).
Local Abbreviation other_getter:=(fun q=>Yl9[strlit "get_account"]q&&negb(sender_site q)).
Example small_checked:prefix_target Yb4[](Yh(Yax 241))=Some YTB/\prefix_target Yb4[](Yh(Yax 242))=Some YTC/\ excludes_site small_call(fun _=>true)YTB=true/\excludes_site small_call(fun _=>true)YTC=true/\ excludes_site other_getter(fun _=>true)(Yh(Yax 241))=true/\excludes_site other_getter(fun _=>true)(Yh(Yax 242))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlK9(e:S)bs pl rows n bo arr tx log builder msg fence first key:Yam e bs pl rows n bo arr tx log builder msg fence first ->Yb1 e bs tx ->Ycv bs tx msg fence first e key ->Ya e(strlit "addr")key ->YlJx e.
Proof.
intros Rm Ix[Sep|New]A;refine(YlK0 bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj _ A))).
- assert(Look:Yec e bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Ygl e bs tx key Ix Look)).
- destruct New as(Al&_&Own).
right;exact(proj1(Ygs6 e bs tx msg fence first key(conj Al Own)Ix)).
Qed.
Theorem YlKA {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->List.In f YTg ->lreach(Yh(Yax op))h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ytv b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YklT input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
pose proof(Yaa _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct small_checked as(T1&T2&X1&X2&G1&G2).
assert(At:exists c',reached(YeD op)h c' x/\YN c' f args/\ (c'=c \/exists k0 sh q,c=DecCall k0 sh f args q/\c'=DecCall k0 sh f args(before_mark Yb4 q))).
{ assert(Tg:exists target,prefix_target Yb4[](Yh(Yax op))=Some target/\excludes_site small_call(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlK8 _ _ _ T _ _ _ _ _ L Here)as[A|(v&Lv)];[exact A|exfalso].
pose proof(Y3j small_call small_call _(Y3k small_call small_call _ _ _ _ X Lv))as No.
rewrite(YvH YTg _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs&Img).
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- assert(Yes:sender_site site=true).
{ assert(X:excludes_site other_getter(fun _=>true)(Yh(Yax op))=true)by(destruct Op as[->| ->];assumption).
pose proof(Y3j other_getter other_getter _(Y3k other_getter other_getter _ _ _ _ X L))as No;cbv beta in No.
rewrite(YvH[strlit "get_account"]_ _ _ Here eq_refl)in No;apply Bool.negb_false_iff in No.
destruct Img as[->|(k0&sh&q& -> & ->)];exact No. }
destruct(Ykle input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Buf At Yes Hs)as(Ix&Keep&Reg).
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(Yi5N op h x ev bs pl rows n bo arr tx log builder msg fence first site args b ls rt Op Mh Fr Ev At Yes Hs Enter Ix(YLY op s h x ev bs pl rows n bo arr tx log builder msg fence first Fr Eq RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first s x addr Reg Key)))as(key&Key&Arg).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlK5;[exact(proj1 Mx)|].
refine(YlK9 en bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
destruct Key as[SeparateKey|New];[now left|right].
exact(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ eq_refl)New).
- assert(op=241)as ->.
{ destruct Op as[->| ->];[reflexivity|exfalso].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
destruct site;cbn[YN]in Hs;try contradiction;destruct Hs as[->_];discriminate No. }
assert(Mk:alive_call site=true)by(destruct site;cbn[YN]in Hs;try contradiction;destruct Hs as[->_];reflexivity).
destruct(Yi6s input ctxt s0 k lower 241 h x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U P(or_introl eq_refl)Mh Fr Floor Order J Cbk Root At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 Mh)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(Rm&_&Id).
pose proof(YYb 241 h ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mh Fr(proj1 J)site x args b ls rt At Hs Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlK6;[exact(proj1 Mx)|].
exact(YlK9 inner bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- assert(Sd:YlJx(set_locals ls(dec_clock x))).
{ apply YlK1;exact(Yi6P input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(code_ready(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlJx(set_locals ls(dec_clock x))).
{ apply YlK1;exact(Yi6P input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlK7(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QP0.
Module QwP.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QLI QE8 QLA QOI Qbj Qah QbO Qac QyU Qai QJ Qab QBa QY Qdm QG Qba.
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
Import Qao QQ Qaa QOc Qld Qkz QjZ QuB QDp QAI QMx Qqr QCL.
Import QuB QDp QAI QMx Qqr QCL QWb QzV QnM Qim QdcN Qu2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
Lemma read_start_one(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->Ytv Yfw(Yi0 e)) ->Ytv child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->Ytv Yfw z) ->Ytv Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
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
Theorem generic_quiet_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymy g ->Ytv Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ytv Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End QwP.
Module QHN.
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
Import QdU Qat Qd5 QaF FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QBc Qqf QcOM QBa Q4Z Qay Qra SiteTracker QcK QdMh QdMk QdMt Qmm Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qt9 Qw0 Qv1 QAG QQW QCQ Qav QnM Qim QdcN Qu2 QwP QP0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlKB:=strlit "generic_call"::YTg.
Example read_paid_closed:forallb(YaG read_mark read_safe)(functions guestAst)=true/\ excludes_site read_mark(fun f=>in_list YlKB f||read_safe f)(Yh guestFn_op_call)=true/\ excludes_site read_mark(fun f=>in_list YlKB f||read_safe f)(Yh guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(Yl9[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Section TrackCache.
Context(cacheTag:Ygv).
Theorem YlKC {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ytv Ybm g) ->Ytv(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlKB f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Ykq read_mark(in_list YlKB)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ exact(YlKA input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first c caller f args b ls rt D Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ Small L Here Enter t In). }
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
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QHN.
Module QES.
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
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6.
Import QcK Qmm QcN QcO QeX Qxc Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv0 Qv1 QfE QsC Qdm QAG QCQ QzV QSW QnM Qim QwP QHN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YlKD(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->Ytv(bodyof f)h).
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlKE op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->Ytv(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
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
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(YlKC(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(YklP s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_ready(item,(0,address))ws kb(Yoa s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma YlKF op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->YlKD f k.
Proof.
intros Op B;unfold YlKD,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlKE op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlKG:YlKD(strlit "op_call")241.
Proof. apply(YlKF 241);[now left|vm_compute;reflexivity]. Qed.
Theorem YlKH:YlKD(strlit "op_callcode")242.
Proof. apply(YlKF 242);[now right|vm_compute;reflexivity]. Qed.
End QES.
Module QRq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT QU QDS Qav Qao QAE Qgy QQ Qaq QJ QN QcLq Qbd7 Qac QY QjG Qab Qaj QcLC Qak Qp0 QCE QbFf Qbd6 Qad Qai QG QbO.
Import SourceSemantics Parameters.
Import extra.
Import QaL QNl QcLE QOQ Qaa QcLF QBB QlC QbS8 QAE QkW QcLG QaF QLi QbZ Qas Qb1 QhX QbO.
Import QcLr Qqe QLX QbS7 QsJ ReachKey Q0g.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qgy Q1E QmG Q3k QnN Q3r Q4I.
Import Qp0 QLX QsJ Q3Z Q3Y Q3q QkW QAE QWy Q1S Q1m Q23 QZm QLi Q3N Q5b QQx Qha Qaj QaT Q4C QUg QGb Qtk QUX QQh QbZ Qud Qa6 QlU Qkf Qau QLm Qb1 QT QU QDS QaF QbI Qqe QbO QbF Qac Qai Qab Q1F QmM Q4S QfL QY QaL QhX Qas Qat QYz Qaa Qao QQ Qaq QJ QAC Qpv QN QG Qak Qad QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Import QQW Qw0 QaN SiteTracker QNl QRG Qu2 Qim Qxg Q1D Q0Q QVb QdU QOQ.
Import Qav Q3j QcMB QlC QBB QjG QP0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YlKI {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(reached_trans _ _ _ _ _ _ Rz R)as At.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaS _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhs op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3K]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Yga3 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YO5 x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi4r input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (YoT en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (YiT x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
Definition YGy:list funname:=[strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation YiYn:=(Yl9 YGy).
Definition YlKJ op:=match prefix_target YgO[](Yh(YgC op))with Some q=>q|None=>panLang.Skip end.
Example light_checked:prefix_target YgO[](Yh(YgC 244))=Some(YlKJ 244) /\prefix_target YgO[](Yh(YgC 250))=Some(YlKJ 250) /\ excludes_site YiYn(fun _=>true)(YlKJ 244)=true/\excludes_site YiYn(fun _=>true)(YlKJ 250)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlKK {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(YgC op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->List.In f YGy ->lreach(Yh(YgC op))h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Ytv b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YlKI input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
pose proof(Yaa _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct light_checked as(T1&T2&X1&X2).
assert(At:exists c',reached(Ydz(Yh(YgC op)))h c' x/\YN c' f args).
{ assert(Tg:exists target,prefix_target YgO[](Yh(YgC op))=Some target/\excludes_site YiYn(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlK8 _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)];[exists c';split;assumption|exfalso].
pose proof(Y3j YiYn YiYn _(Y3k YiYn YiYn _ _ _ _ X Lv))as No.
rewrite(YvH YGy _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs).
destruct In as[<-|[<-|[]]].
- assert(Sd:YlJx(set_locals ls(dec_clock x))).
{ apply YlK1;exact(Yi6G input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(code_ready(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlJx(set_locals ls(dec_clock x))).
{ apply YlK1;exact(Yi6G input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlK7(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QRq.
Module QdcO.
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
Import QCN Qjr QBK QA3 QIJ QIh QdU Qb3 Qih Qgf QeB Qat QT Qag QU Qaw Qan QaF QaV Qah Qa8 Qni QaE Qxn Qce Qbg QQ Qa9 Qac Qai Qdh Qaf QsM QJ Qb0 Qaj QmG QFC QHx QY QN Qdm SiteTracker QG Qay Qbx.
Import QEF Qab QBG QrB Qsx QpX Qdu Qaq QbO QCK.
Open Scope N_scope.
Import Qim.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import QIX Qjl.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YlKL input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya5 start ws ->YsA log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Ytv move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(YlJz input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YHm _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem YlKM input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya5 boot ws ->YsA log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->Ytv body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(YlKL input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)RR(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QdcO.
Module QdcP.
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
Import Qjr QQk QBG QbYz Qbi1 QA3 QbZ0 QdU Qb3 QT Qag QU Qcl QCy Qb1L Qan Qao QaG Qgy QQ Qa9 QbF Qac Qai Qkz Qaq QJ Qab QjZ QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Example second_checked:contextual_prefix_check(fun _=>false)YgRW YgRX YgRV=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbi2.
  Theorem YlKN input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped h ->Yl h=Yl o ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcD bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->lower<=clock x ->exists key,Ycv bs tx msg fence first x key/\ Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here Tx.
destruct(YghZ input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
exists key;assert(Ready:Ycv bs tx msg fence first x key/\Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y5g in Next,Path.
apply Yf9 in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj Key(conj I(conj Orig(eq_sym(proj2 Here))))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgRV w).
{ exact(reached_child _ _ _ _ _ _ Path(Yur _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y55 _ _ _ _(Yaa _ _ _ _ Later)))).
destruct(Ygn9 input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first _ p l0 ret val D(reached_trans _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu)as(Pass&Iu&_).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YE w ev).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
split.
{ exact(YgnB w x ev bs tx msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YgU y w bs tx msg fence first key(Yfa y u w bs tx msg fence first Pass(Ya3 u w bs tx msg fence first eq_refl))Key) (Yfdn y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact(YgRa w x ev bs pl rows n bo arr tx log builder msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YiT u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) (Yfdn y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact Ready.
Qed.
End QdcP.
Module QdcQ.
Import QrB.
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
Import Qjr QcC QBK QdU QJN Qat Qb1 Qd5 Qnn QaF QbR QbI Qhy Qqe Qac Qai QJ Qb0 QcVK QcVM QmG QcVT QFC QeK QN Qar Qdm Qau QG Qae.
Import Qab QrB QFi QpX Qdu Qav QaU Qaq QbO SiteTracker QY QQ Qah QU QT QaE.
Import Qbf QBG QPE QbUv Qcl Qao Qcd Qbm QAJ QbF QdH Qaj QcK Qsx QhM QCK QdLI.
Open Scope N_scope.
Import SourceSemantics.
Import Qjl QdLJ QdLK QdLL.
Import Parameters.
Import Qaa Qad Qb3 QA3 Qtj Qu2 Qim Qxg QP0 QRq QdcO QdcP QbYT Qch.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YlKO:list funname:=[strlit "move_ether";strlit "is_account_alive";strlit "get_account"].
Lemma YlKP:excludes_site read_mark(fun f=>named YlKO f||read_safe f)opcode=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlKQ:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlKR:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma one_argument(x:S)f v key body0 body ls rt:code x=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,One)) ->Ya x v key ->QJ.entry_call x f[Var Local v]body ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")key.
Proof.
intros C Fn H(vs&Read&L&_);cbn[extra.OPT_MMAP eval]in Read;unfold Ya in H;rewrite H in Read;injection Read as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
unfold Ya;cbn[set_locals locals];reflexivity.
Qed.
  Theorem YlKS input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ya5 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcK s ev b len \/Yop ws item b len)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yl h=Yl s ->Ytv opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(Ykj6 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YsA log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaM _ _ _ Nest))).
set(Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YI1 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@Y49 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YN6 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaZ o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgPJ h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,YCg f=true ->lreach opcode h q u ->YN q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold YCg in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(Y2v x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YWm x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgPK f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(ready_lexical YlKO opcode h(proj1 Mh)YlKP _).
intros f c x args b1 ls rt Nf Ac0 Here En.
pose proof(Yaa _ _ _ _ Ac0)as Ac.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(path_mapped _ _ _ _ Mh Ac)as Mx.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 Eq B)as Bh.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
unfold named,YlKO in Nf;cbn[existsb]in Nf;rewrite !orb_true_iff,!bool_decide_spec in Nf.
destruct Nf as[->|[->|[->|Nf]]];[| | |discriminate Nf].
- destruct(YiO5 opcode h Step lower YN6 YCg Mh Same Atom Calls c x destruct_checked Ph Ac Lx)as[(L&_&Px)|[(a&v&Leaf&_&_&_&In)|(a&v&f&xs&b2&ls2&rt2&_&Lex&Here2&En2&_&_&In)]].
+exact(YlKM input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq L Here Px En(late_reached _ _ _ _ _ Late Inside)).
+rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here).
+destruct(no_move_inside h a v f xs b2 ls2 rt2 c x args(proj1 Mh)(Yaa _ _ _ _ Lex)Here2 En2 In Here).
- destruct(YU2 h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 c args Mh Bh Floor Ac0 Here)as(Ix&Addr& ->).
rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En).
pose proof(one_argument x _ _ _ _ _ _ _(proj1 Mx)YlKQ Addr En)as Arg.
pose proof(YfE x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo0&Hi0&_);change(scratchStart<=w2n ev)in Lo0;change(w2n ev+280<=2965299200)in Hi0.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlK6;[exact(proj1 Mx)|].
exact(YlK9 _ bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- destruct(YlKN input ctxt s0 k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 c args lower D(reached_trans _ _ _ _ _ _ Site Hit)U P Mh Eq Bh Target Floor Order Ac0 Here Lx)as(key&Key&Ix&Addr& ->).
rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En).
pose proof(one_argument x _ _ _ _ _ _ _(proj1 Mx)YlKR Addr En)as Arg.
pose proof(YfE x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlK5;[exact(proj1 Mx)|].
refine(YlK9 _ bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
exact(YgU x(set_locals ls(dec_clock x))bs tx msg fence first key(Ya3 x(set_locals ls(dec_clock x))bs tx msg fence first eq_refl)Key).
Qed.
End QdcQ.
Module QdcR.
Import QrB.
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
Import Qrp QdU Qb3 Qat Qja Qd5 Qnn QaF Qa5 Qao QbR QaG QbI Qah Qbr QaR QQ QaI QbF Qh3 Qji Qai QpS QJ Qab Qaj QeG Qsx QmG Qtz Qty Qtl QtA QiH QhE QlL Qgw Qgz QfL QaQ QN QG QlX Qov Qhy Qj1 Qk0 QT QaL Qxf QtF Qcu QfR Qeq Qdm QdN Qjl Qmm Qyo.
Open Scope N_scope.
Import Qch Qv0 Qim QdcQ QES Qxc Qxl QwW.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem YlKT input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yl h=Yl s ->Ytv opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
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
pose proof(Ys3 x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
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
assert(Os:YuH s).
{ exact(YEW x s Begin Order). }
assert(Fields:Yva s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi1E s ev rec tail l Os Ca X)))))). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(YlKS input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
Import Qm6.
Import QcK Qmm QcN QcO QeX Qxc Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QaQ QN QG QlX.
Import QlU Qau QwJ QdN Qkf Qv0 Qv1 Qdm QAG QCQ QzV QSW QnM Qim QwP QHN.
Open Scope N_scope.
Import Qch QES.
Local Opaque evaluate Yi guestAst evaluate_decls.
Theorem YlKU:YlKD(strlit "op_selfdestruct")255.
Proof.
unfold YlKD,opcode_place.
assert(B:bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity);rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlKT input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
End QdcR.
Module QTN.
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
Import QrB QdU Qb3 Qja QbZ Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qag Qch Qcl Qjd Qjt QaG QoS Qng Qo6 QbK QbO QaI Qac QnL QjS Qob QY Qoj Qaw QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO QeX Qxc Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv0 Qv1 QfE QsC Qdm QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import byte.
Import QIh QFC QpX Qdu Ql9 QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ Qqr QWb QiY QO7 QaN Qgv Qtk QgW QHo QGQ QfE Qqe QJp QAC QIp Qld.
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
Import QrB Qnn Qh3 QpS Qsx QmG Qtz Qty Qtl QtA QlL Qxf QtF QfR Qeq Qdm Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QaL QoM Qpn QpN QsI QjP Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0 QT Qag Qch Qjd Qjt QaG QoS Qng Qo6 QbK QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm QcN QcO QeX.
Import Qxc Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QsC QdU Qb3 Qat.
Import Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai.
Import QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX QlU Qau QwJ QrY QdN Qkf Qv1 QQ7 QHj QjG Qcl QkG QbZ Qw0 Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qim Qu2 QwP QlC QBB Qav QRq QES.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Theorem YlKV op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->(op=244 \/op=250) ->reached Yz s(Yh(YgC op))h ->Yl h=Yl s ->forall f c y args b ls rt,List.In f YGy ->lreach(Yh(YgC op))h c y ->YN c f args ->QJ.entry_call y f args b ls rt ->Ytv b(set_locals ls(dec_clock y)).
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late Op Hit Eq f c y args bb ls rt In L Here En.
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
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
exact(YlKK input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first c y f args bb ls rt D Site Hit U Prior Run Low Op Eq(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Buf Arena Runtime Layout Wl W1 W2 In L Here En).
Qed.
Example read_quiet_shape b:prefix_target YgO[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Ypn(quiet_op b))))(quiet_tail b)) /\ hasc(strlit "generic_call")(quiet_tail b)=false/\ excludes_site(Yl9[strlit "generic_call"])(fun _=>true)(Ydz(quiet_body b))=true/\ excludes_site read_mark(fun f=>named(strlit "generic_call"::YGy)f||read_safe f)(quiet_body b)=true/\ keeps_key(strlit "cur_cont")Ynd(Ydz(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem YlKW b(h x:S)c a:lreach(quiet_body b)h c x ->YN c(strlit "generic_call")a ->a=fst(Ylj(Ypn(quiet_op b))) /\exists pre,evaluate(Ydz(quiet_body b),h)=(None,pre) /\Yx pre=Yx x.
Proof.
intros L Here.
destruct(read_quiet_shape b)as(Cut&N1&Fr&_).
destruct(cut_state(Yl9[strlit "generic_call"])YgO ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr(YvH[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(Yf9 _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem YlKX b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yl h=Yl s ->Ytv(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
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
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(ready_lexical(strlit "generic_call"::YGy)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yh(YgC(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(YlKV(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlKW b h y c args L Here)as(Ea&pre&Run&Same).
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
refine(generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(YeQ input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma YlKY b f k:bodyof f=quiet_body b ->YlKD f k.
Proof.
intros B;unfold YlKD,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(YlKX b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlKZ:YlKD(strlit "op_delegatecall")244.
Proof. apply(YlKY true);vm_compute;reflexivity. Qed.
Theorem YlKa:YlKD(strlit "op_staticcall")250.
Proof. apply(YlKY false);vm_compute;reflexivity. Qed.
End QTN.
Module QVm.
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
Import QrB QdU Qd5 Qao QbR QbI QbF Qji QpS Qsx QmG Qtz Qty Qtl QtA QlL QfL Qk0.
Import Qxf QtF.
Import QfR Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QZ QT Qag Qch Qcl Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6.
Import QcK Qmm QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw Qgz QfL QqM QN QG.
Import QlU Qau QwJ Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import byte.
Import QIh QFC QpX Qdu Ql9 QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QgW QHo QGQ Qqe QJp QAC QIp.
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
Import QrB QpS Qsx QmG Qtz Qty Qtl QtA QlL Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QaL QoM Qpn QpN QsI QjP Qad Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QZ QT Qag Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcO.
Import Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw Qgz QfL QqM QN QG QlU Qau QwJ Qkf Qv1 Qcl Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qim Qu2 QwP Qxg Qav QRq QES.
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
Import QrB QdU Qd5 Qao QbR QbI QbF Qji QpS Qsx QmG Qtz Qty Qtl QtA QlL QfL Qk0.
Import Qxf QtF.
Import QfR Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QZ QT Qag Qch Qcl Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6.
Import QcK Qmm QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw Qgz QfL QqM QN QG.
Import QlU Qau QwJ Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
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
Import QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad QAJ QXI Q15 QdU QyU Q0p QT5 QFk QE4 QTN QES Qxg Qu2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SiteTracker.
Definition YOE:prog 64:=Yh guestFn_op_selfbalance.
Definition YlKb:prog 64:=DecCall(strlit "a")One(strlit "get_account")[YGZ]balance_tail.
Example self_checked:hasc(strlit "get_account")YsX=false/\hasc(strlit "get_account")balance_tail=false/\ excludes_site read_mark(fun f=>named[strlit "get_account"]f||read_safe f)YOE=true/\ keeps_key(strlit "ev")Ynd YsX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlKc {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->q=Seq a b \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfPn _ _ _ _ R)as[[->_]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YlKd:YOE=Seq YsX YlKb.
Proof. vm_compute;reflexivity. Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlKe input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->reached Yz s YOE h ->Yl h=Yl s ->Ytv YOE h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Hit Eq.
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
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YE s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YfD bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(ready_lexical[strlit "get_account"]YOE h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlKd in L.
assert(Pick:exists mid,evaluate(YsX,h)=(None,mid) /\lreach YlKb mid c y).
{ destruct(YlKc _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]]; [contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(Yf9 _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)]; [|exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N2)].
assert(args=[YGZ])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YI _ _ _ _ Fee Mh)as Mm.
assert(b=Yh guestFn_get_account)as ->by(rewrite(Qch.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(YiAe h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Y5N s h en ev(YPv s h ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YE en ev).
{ change(YE mid ev);unfold YE.
rewrite(Yap _ _(proj1 active_writer_table)(YsX,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
pose proof(YFy ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en(conj Active(conj Runtime(conj Cache Reads)))Keep(eq_trans Ae(eq_sym Active))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
destruct EnIx as(_&Live&_&Re).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yzr s h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Runtime)Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Re)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[Lo|Hi]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target Live Re Lo).
- left;left;exact(conj(proj1 Re)Hi).
- right;exact R. }
assert(Rng:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lm as[->|Q];[left|now right].
pose proof Runtime as(hp0&_&_&_&_&_&Cap&_&_&_&Fit1&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
assert(PtM:Yj mid ev 112=panSem.Word cm).
{ unfold Yj;rewrite(YfYl h mid ev None _ Mh Ah);[exact Pt| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(NaM:Yj mid cm 32=panSem.Word target).
{ unfold Yj;rewrite(YfYl h mid ev None _ Mh Ah);[exact Name| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Rng as[Rng|Rng];[|rewrite(Yo ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Rng;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YlK5 en(proj1(YI _ _ _ _ Fee Mh))(YlK0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target en(conj Live(conj Phase _)))).
pose proof En as(vs&Args&Look&_).
rewrite(YfYm mid ev cm target vs Mm Fr Ae PtM NaM Args)in Look.
rewrite(proj1 Mm)in Look;unfold lookup_code in Look.
assert(Dg:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite Dg in Look;destruct(andb _ _)in Look;[|discriminate Look];injection Look as<- _.
unfold Ya,en;cbn[set_locals locals];reflexivity.
Qed.
End Heads.
Theorem YlKf:YlKD(strlit "op_selfbalance")71.
Proof.
unfold YlKD,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=YOE)by(vm_compute;reflexivity);rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(YlKe input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End QVm.
Module QWf.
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
Import Qat FrameIterationWork Qa5 QaR QaI QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN QG Qa3.
Import Qrc QcU Qgw Qpe Qh0 Qbr QT QsI Qjg.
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
Import Qa5 Qjv QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qch Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab QY Qoj QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK QcN QcO Qhq.
Import FrameIterationWork Qor.
Import Qxc QwF QwW Qjl.
Import Qv0 QhM Qra IRBackCapBuilderShift Qkr QcL QiX QmN.
Import QdcR QW5 QCL Qim Qu2 QES QTN QVm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Definition YDg:list(funname*N):=[(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_staticcall",250);(strlit "op_selfbalance",71);(strlit "op_selfdestruct",255)].
Lemma YlKg:List.Forall(fun c=>YlKD(fst c)(snd c))YDg.
Proof. repeat constructor;[exact YlKG|exact YlKH|exact YlKZ|exact YlKa|exact YlKf|exact YlKU]. Qed.
  Definition numbers(p:prog 64):list N:=List.map(fun e:exp 64=>match e with panLang.Const w=>1+w2n w|_=>0 end)(fst(QlC.Ylj p)).
Fixpoint same_numbers(a b:list N):bool:=match a,b with[]%list,[]%list=>true|cons x a,cons y b=>(x=?y) &&same_numbers a b|_,_=>false end.
Definition Ym6 f(p:prog 64):bool:=Ylo p(bodyof f) &&same_numbers(numbers p)(numbers(bodyof f)).
Lemma YuX f p:Ym6 f p=true ->Ylo p(bodyof f)=true.
Proof. intro H;apply andb_true_iff in H as[H _];exact H. Qed.
Definition pick(l:list(funname*list funname))f:list funname:=match List.find(fun a=>bool_decide(fst a=f))l with Some a=>snd a|None=>[]end.
Definition code_family:=Eval vm_compute in List.map(fun c:funname*N=>(fst c,Yob(bodyof(fst c))))YDg.
  Definition Yof(f g:funname):bool:=true.
Example code_checks:List.forallb(fun c=>let f:=fst c in round_check f(snd c) &&forallb(YtM[f](Ym6 f)(Yof f))(functions guestAst) &&Qav.excludes_site(Ym6 f)(Yof f)YR&&forallb(YaG(fun p=>Ylo p(bodyof f))(in_list(pick code_family f)))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Ylo p(bodyof f))(in_list(pick code_family f)))(YFZ(bodyof f)) &&forallb(in_list(pick code_family f))(ep_callees(bodyof f)) &&Ym6 f(bodyof f))YDg=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlKh:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YDg ->forall z,reached YR h(bodyof(fst c))z ->Ytv(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->Ytv(bodyof(fst c))h)_ YlKg)as All.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(YtI start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Yhh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YoH[f](Ym6 f)(Yof f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Yhh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(Ypx _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(YuX _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
  Theorem YPL d C(region:prog 64)(rows:list YbU):covered_starts(fun _ _ s0 k=>YgB d s0 k ->forall s t,reached QG.entry_call(set_clock k s0)region s ->evaluate(region,s)=(None,t) ->List.Forall(Ybx C region s)rows) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)region s ->evaluate(region,s)=(None,t) ->List.Forall(Ybx C region s)rows).
Proof.
intro A;refine(YWA d _ _ A _).
intros input ctxt s0 k Cm B s t Hs Run.
pose proof(B(raised d s)(raised d t)(YxH d _ _ _ _ Hs)(YCv d _ _ _ _ Run ltac:(discriminate)))as Rows.
refine(List.Forall_impl _ _ Rows);intros a Row ps body sh D x vs At M H Lo Sh Rg r u w E N W Al.
pose proof(YZc _ _ _ _ Cm(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(Row ps body sh D(raised d x)vs(YxH d _ _ _ _ At)M H Lo Sh Rg r(raised d u)w(YCv d _ _ _ _ E N)N _ Al).
rewrite(Y1Z _ d body x Cs);exact W.
Qed.
End QWf.
Module QdcS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT Qao QAE QQ Qaq QJ QN.
Open Scope N_scope.
Import ListNotations.
Import Qbd7 QY QjG Qab QcLC Qp0 QCE Qbd6 QG QbO.
Import SourceSemantics Parameters.
Import extra.
Import QaL QNl QcLE QOQ QcLF QBB QlC QbS8 QAE QcLG QaF QLi QbZ Qas Qb1 QhX QbO.
Import QcLr Qqe QLX QcLs QbS7 ReachKey Q0g.
Import Qwd QfE QcMC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT Qao QAE QQ Qaq QJ QN.
Open Scope N_scope.
Import ListNotations.
Import Qbd7 QY QjG Qab QcLC Qp0 QCE Qbd6 QG QbO.
Import SourceSemantics Parameters.
Import extra.
Import QaL QNl QcLE QOQ QcLF QlC QbS8 QAE QcLG QaF QLi QbZ Qas Qb1 QhX QbO.
Import QcLr Qqe QLX QcLs QbS7 ReachKey Q0g.
Import Q3j QcMD QBB.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
  Theorem YlKi(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->forall site x args p ls rt,reached(Ydz(Yh f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->P(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi4w op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi4v op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
exact(YoT x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px).
Qed.
Theorem YlKj(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Ysf(YeD op)e P ->forall site x args p ls rt,reached(YeD op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->P(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgR9 op Op)as(Cut&Only&Scan&_).
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:Ysf(YMl op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi6V op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6X op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
exact(YoT x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px).
Qed.
End QdcS.
Module QdcT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN QQ SiteTracker QJ QaL Qiq Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QDr QvH QoA Qbb QHr.
Import Qm6 Qb1 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import QEI Qays QbS Qf5 Qfc QiX QTw.
Local Opaque evaluate Yi guestAst.
  Theorem YlKk {F}(u:state 64 F)c row ev rest b ls rt bs pl rows n bo arr tx log builder msg fence first:mapped u ->Yam u bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->Ybi u ev msg -> (c,row)=(168,Build_record_table 152 20 24 4) \/(c,row)=(176,Build_record_table 160 52 56 4) ->QJ.entry_call u(strlit "htab_set")(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w c)])::rest)b ls rt ->exists hp r,YIb(set_locals ls(dec_clock u))hp r.
Proof.
intros M Ru Ev Links Cr En.
destruct(YeVM u(strlit "htab_set")_ ev c rest b ls rt(proj1 M)(or_introl eq_refl)Ev En)as(tab&T&Slot).
destruct Links as(L1&L2).
assert(Row:List.In row(owner_rows warm_fields) /\Yj u(owner_record warm_fields bs tx msg)(record_offset row)=Word tab).
{ unfold Yj in*;destruct Cr as[Cr|Cr];injection Cr as -> ->;split;[exact warm152| |exact warm160|];cbn[owner_record record_offset].
- exact(Y8O u _ _ tab Slot L1).
- exact(Y8O u _ _ tab Slot L2). }
destruct Row as(Row&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Yhd u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,Yai;right;split;reflexivity).
assert(In0:YA fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(YeUg en bs pl rows n bo arr tx log builder msg fence first warm_fields row tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exists hp',r;exact Rd.
Qed.
End QdcT.
Module QWO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qay QT QN QQ Qao QaL.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics.
Import QG Qai Qa9 QU Qah Qac QJ QbO QbYO QbI3 QEZ QbYV.
Import BBCopy QaJ.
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
Import QaC Qat QU FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QaQ QN QG Qa3 Qay.
Import Qrc QcU Qgw Qpe Qah Qh0 Qbr Qac QT QaL QsI Qjg.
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
Import Qgp QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN QaJ Qay.
Import QU Qat.
Import FrameIterationWork.
Import Qa5 Qjv QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qch Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qaf QJ Qab QY Qoj Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK Qah QQ.
Import FrameIterationWork.
Import Qxc Qjl.
Import Qra IRBackCapBuilderShift Qkr QcL QiX.
Import QW5 QCL Qu2.
Open Scope N_scope.
Import QbMq Qnr QdcT Qtj QOQ QbYV QbI3 QEZ.
Import QaT FirstDirectRows Qp0 Qaq QaQ Qra QW5 QcK QCL Qw0 Qjl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition set_ok {F}(x:state 64 F):Prop:=exists hp r,YIb x hp r.
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation costb:=(Yh guestFn_calculate_delegation_cost).
Definition set_mark(p:prog 64):bool:=Ylo p setb.
Definition YlKl:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "htab_set"].
Definition YlKm f:=negb(in_list YlKl f).
Definition get_mark(p:prog 64):bool:=Ylo p getc.
Definition get_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_code"].
Definition YEM f:=negb(in_list get_users f).
Example set_closed:forallb(YaG set_mark YlKm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_closed:forallb(YaG get_mark YEM)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_self:get_mark getc=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlKn(f:funname):bool:=bool_decide(f=strlit "htab_set").
Example set_scopes:excludes_site set_mark(fun f=>YlKn f||YlKm f)getc=true/\excludes_site set_mark(fun f=>YlKn f||YlKm f)warmb=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Y5P(p:prog 64):=Yob p.
Definition YJU(p:prog 64):bool:=forallb(YaG(fun q=>Ylo q p)(in_list(Y5P p)))(functions guestAst) && (forallb(excludes_site(fun q=>Ylo q p)(in_list(Y5P p)))(YFZ p) &&forallb(in_list(Y5P p))(ep_callees p)).
Example own_checked:YJU setb=true/\YJU getc=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yp7 {F} p(e:state 64 F)u:YJU p=true ->Ylo p p=true ->code e=Yi ->reached p e p u ->u=e.
Proof.
intros H Sm C At;apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3].
exact(proj2(Ypx _ p e p u H1 H2 H3 C At Sm)).
Qed.
Lemma YlKo {F} root(e u:state 64 F):code e=Yi ->excludes_site set_mark(fun f=>YlKn f||YlKm f)root=true ->reached root e setb u ->exists c x args b ls rt,lreach root e c x/\YN c(strlit "htab_set")args/\QJ.entry_call x(strlit "htab_set")args b ls rt/\u=set_locals ls(dec_clock x).
Proof.
intros C O At.
destruct(Ykq set_mark YlKn YlKm set_closed root e _ u C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(YJ _ _ C _ _(Yaa _ _ _ _ L))as Cx.
assert(b=setb)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
exists c,x,args,setb,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(Yp7 setb(set_locals ls(dec_clock x))u(proj1 own_checked)ltac:(vm_compute;reflexivity)Cx In).
Qed.
Theorem YlKp {F}(e u:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yga e ev rec root bs pl rows n bo arr tx log builder msg fence first ->reached warmb e setb u ->set_ok u.
Proof.
intros M(_&_& (Ex&_) &Links&a&b0& (Rm&_))At.
destruct(YlKo warmb e u(proj1 M)(proj2 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
cbn[Yh guestFn_warm_address body]in L.
destruct(YeVO _ e x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&Ea).
rewrite<-Ea in En.
exact(YlKk e 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first M Rm Ex Links(or_introl eq_refl)En).
Qed.
Lemma YlKq {F}(e u:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YD bs)) ->reached getc e setb u ->set_ok u.
Proof.
intros M Rm Order Sk At.
destruct(YlKo getc e u(proj1 M)(proj1 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;exact(QhH.active_key_region bs pl rows n bo arr tx log builder)).
change(YZ e bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first))in Rm.
exact(Yftm e x c args(YD bs)bs tx msg fence first _ 64 b ls rt M Rm Own ltac:(lia)Sk ltac:(pose proof(proj2 Order);lia)L Here En).
Qed.
Theorem YlKr input ctxt s0 k(ex e u:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start extb ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YLs ex bs pl rows n bo arr tx log builder msg fence first ->reached extb ex getc e ->lower<=clock e ->reached getc e setb u ->set_ok u.
Proof.
intros D start At U P(target&Sponge&Order&Ready&Addr&Target)Rg Time Ru.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(YPj input ctxt s0 k ex _ e D At Rg)as(bs' &Bs' &Sk).
assert(Sh:exists q,extb=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q/\ exists r2 p2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2 p2/\get_mark extb=false/\get_mark q=false/\excludes_site get_mark YEM p2=true)by(eexists;split;[reflexivity|do 2 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]]).
destruct Sh as(q&Sh&r2&p2&Shq&K1&K2&X2).
rewrite Sh in At,Rg,K1.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Qjl.step_call _ _ _ _ _ _ get_mark _ e K1 get_self Rg)as[(b&ls&rt&En&In)|(b&ls&rt&v1&z&En&Body&_&_&In)];pose proof(Qch.entry_body ex _ _ _ _ _(proj1 Mx)En)as Eb;change(bodyof(strlit "get_account"))with(Yh guestFn_get_account)in Eb;subst b.
{ exfalso.
assert(X:excludes_site get_mark YEM(Yh guestFn_get_account)=true)by(vm_compute;reflexivity).
pose proof(Qav.YaS _ _ get_closed _ _ _ _(proj1 Mx:code(set_locals ls(dec_clock ex))=Yi)X In)as No;vm_compute in No;discriminate No. }
set(en:=set_locals ls(dec_clock ex))in*.
assert(Aen:Ya en(strlit "addr")target).
{ pose proof En as(vs&Av&L&_);cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L];reflexivity. }
pose proof(YbI _ _ _ _ _ _ _ _ _(reached_root _ ex)(conj eq_refl eq_refl:YN(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]q)(strlit "get_account")[Var Local(strlit "addr")])En)as Rin.
pose proof(Yay _ _ _ _ In)as Tz.
assert(Low:lower<=clock z)by(change(clock e<=clock z)in Tz;lia).
pose proof(YfE ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Rin)U P Low Sponge Rm Cache Idx Order Aen(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
set(m:=set_var _ _ _)in*.
pose proof(YfE z m _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
assert(Mm:mapped m)by exact(YI _ _ _ _ Body(Mx:mapped en)).
rewrite Shq in In,K2.
destruct(Qjl.step_call _ _ _ _ _ _ get_mark _ e K2 get_self In)as[(b&ls2&rt2&En2&In2)|(b&ls2&rt2&v2&z2&En2&Body2&_&_&In2)].
2:{ exfalso.
assert(Cm:code(set_var(strlit "c")v2(set_locals(locals m)z2))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body2)(proj1 Mm)).
pose proof(Qav.YaS _ _ get_closed _ _ _ _ Cm X2 In2)as No;vm_compute in No;discriminate No. }
pose proof(Qch.entry_body m _ _ _ _ _(proj1 Mm)En2)as Eb;change(bodyof(strlit "get_code"))with getc in Eb;subst b.
set(en2:=set_locals ls2(dec_clock m))in*.
assert(e=en2)as ->by exact(Yp7 getc en2 e(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 Mm)In2).
pose proof(YfE m en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(Rm2&_).
pose proof Rm2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
exact(YlKq en2 u bs pl rows n bo arr tx log builder msg fence first(Mm:mapped en2)Rm2 Order Sk Ru).
Qed.
Theorem YlKs input ctxt s0 k(ex e u:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start costb ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YLs ex bs pl rows n bo arr tx log builder msg fence first ->reached costb ex getc e ->lower<=clock e ->reached getc e setb u ->set_ok u.
Proof.
intros D start At U P Seed Rg Time Ru.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
assert(Sh:exists sh q,costb=panLang.DecCall(strlit "code")sh(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]q/\get_mark costb=false/\excludes_site get_mark YEM q=true)by(do 2 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]).
destruct Sh as(sh&q&Sh&K1&X2).
rewrite Sh in At,Rg,K1.
destruct(Qjl.step_call _ _ _ _ _ _ get_mark _ e K1 get_self Rg)as[(b&ls&rt&En&In)|(b&ls&rt&v1&z&En&Body&_&_&In)].
2:{ exfalso.
assert(Cm:code(set_var(strlit "code")v1(set_locals(locals ex)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 Mx)).
pose proof(Qav.YaS _ _ get_closed _ _ _ _ Cm X2 In)as No;vm_compute in No;discriminate No. }
pose proof(Qch.entry_body ex _ _ _ _ _(proj1 Mx)En)as Eb;change(bodyof(strlit "ext_code_of"))with extb in Eb;subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _(reached_root _ ex)(conj eq_refl eq_refl:YN(DecCall(strlit "code")sh(strlit "ext_code_of")[Var Local(strlit "addr")]q)(strlit "ext_code_of")[Var Local(strlit "addr")])En)as Rin.
refine(YlKr input ctxt s0 k(set_locals ls(dec_clock ex))e u lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Rin)U P _ In Time Ru).
pose proof Seed as(key&Floor&Order&Ix&A&Look).
exact(Yi3H ex bs pl rows n bo arr tx log builder msg fence first(strlit "addr")key _ ls rt Mx Floor Order Ix A Look En).
Qed.
End QWO.
Module Q4b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 QTq Qat QT Qav Qao QAE QQ Qaq QJ QN Qbd7 Qac QY Qab Qaj QcLC QCE Qbd6 Qah Qai QG QbO.
Import SourceSemantics Parameters.
Import extra.
Import QaL QNl QcLE QOQ QcLF QBB QlC QbS8 QAE QcLG QaF QLi QbZ Qas Qb1 QhX QbO.
Import QcLr Qqe QLX QbS7 ReachKey Q0g.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QgW QaG Q1E QmG Q3k QnN Q3r Q4I.
Import QLX Q3Z Q3Y Q3q QAE QWy Q1S Q1m Q23 QZm QLi Q3N Q5b QQx QCV Qcq Qha Qaj QaT Q4C QUg QGb Qtk QUX QQh QbZ Qud Qa6 QlU Qkf Qau QLm Qb3 Qb1 QT Qd5 QaF QbR QfE QbI Qah QS7 Qqe QbO QbF Qac Qai Qeq Qab Q1F QmM Q4S QfL QY QaL QhX Qas Qat QYz Qao QQ Qaq QJ QAC Qpv QN QG QFk QUl Qdm Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Import QQW Qw0 Qbp QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU Ql9 QOQ Qzr.
Import Qav Q3j QcMB QlC QBB QP0.
Open Scope N_scope.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QgW QaG Q1E QmG Q3k QnN Q3r Q4I.
Import QLX Q3Z Q3Y Q3q Qav QAE QWy Q1S Q1m Q23 QZm QLi Q3N Q5b QQx QCV Qcq Qha Qaj QaT Q4C QUg QGb Qtk QUX QQh QbZ Qud Qa6 QlU Qkf Qau QLm Qb3 Qb1 QT Qd5 QaF QbR QfE QbI Qah QS7 Qqe QbO QbF Qac Qai Qeq Qab Q1F QmM Q4S QfL QY QaL QhX Qas Qat QYz Qao QQ Qaq QJ QAC Qpv QN QG QFk QUl Qdm Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Import QQW Qw0 Qbp QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU Ql9 QOQ Qzr.
Open Scope N_scope.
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
Import QrB QoD QdU Qb3 Qja QbZ Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat Qb1 QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO QeX Qhq Qor Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX Qas.
Import QlU Qau QwJ QrY QdN Qkf Qv0 Qv1 QfE QsC Qb1 QhX Qdm QAG QCQ QzV QSW Qav QnM QwP QHN.
Import byte.
Import QIh QFC QpX Qdu Ql9 QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy Qra QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qbp Qgv Qtk QgW QHo QGQ QfE Qqe QJp QAC QIp QhX.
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
Import QrB QoD Qnn Qh3 QpS Qsx QmG Qtz Qty Qtl QtA QlL Qxf QtF QfR Qeq Qdm Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qb1 Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QaL QoM Qpn QpN QsI QjP Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qcu Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN Qa5 QnS QkI QgA QfJ QmF QgG Qa3 Qnf Qbr QaR Qkn Qja Qh0 QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm QcN QcO QeX Qhq.
Import Qor Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QsC QdU Qb3 Qat.
Import Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai.
Import QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX Qas QlU Qau QwJ QrY QdN Qkf Qv1 QbZ Qw0 Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qu2 QwP QlC QBB Qav QRq QES.
Open Scope N_scope.
Import ListNotations.
Import Qtt Qpr Ql6 Qgz Qpp.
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
Import Qat Qb1 QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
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
Import Qgp QbF QbR QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qas QnS QkI QaF QgA QfJ QmF QgG Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qjt QaG QbI QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QJ Qab QY Qoj Qaw QbZ Qah QqA QQ Qai QN Qht QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 Qav QcK Qmm QcN QcO QeX Qah QQ Qhq.
Import QaF FrameIterationWork Qor.
Import Qxc QwF Qyd Qxl QwW Qx6 Qjl.
Import Qv0 QhM Qra IRBackCapBuilderShift QSi Qkr QcL QiX.
Import QdcR QW5 QCL Qu2 QES QTN QVm.
Open Scope N_scope.
Import QRq QP0 QTN QES QWf Q3j QcMD QRG QdcS QWO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation costb:=(Yh guestFn_calculate_delegation_cost).
Definition YlKt:list funname:=[strlit "warm_address";strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation set_call:=(Yl9 YlKt).
Definition warm_mark(p:prog 64):bool:=Ylo p warmb.
Definition YlKu:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "warm_address"].
Definition warm_safe f:=negb(in_list YlKu f).
Definition YlKv(f:funname):bool:=bool_decide(f=strlit "warm_address").
Definition YlKw(f:funname):bool:=bool_decide(f=strlit "ext_code_of") ||bool_decide(f=strlit "calculate_delegation_cost").
Example warm_closed_all:forallb(YaG warm_mark warm_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warm_self:warm_mark warmb=true/\YJU warmb=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition root_ok(p:prog 64):bool:=excludes_site warm_mark(fun f=>YlKv f||warm_safe f)p&&excludes_site get_mark(fun f=>YlKw f||YEM f)p.
Example YlKx:root_ok(Yh(YgC 244))=true/\root_ok(Yh(YgC 250))=true/\ root_ok(Yh(Yax 241))=true/\root_ok(Yh(Yax 242))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_targets: (exists t,prefix_target YgO[](Yh(YgC 244))=Some t/\excludes_site set_call(fun _=>true)t=true) /\ (exists t,prefix_target YgO[](Yh(YgC 250))=Some t/\excludes_site set_call(fun _=>true)t=true) /\ (exists t,prefix_target Yb4[](Yh(Yax 241))=Some t/\excludes_site set_call(fun _=>true)t=true) /\ (exists t,prefix_target Yb4[](Yh(Yax 242))=Some t/\excludes_site set_call(fun _=>true)t=true).
Proof. repeat split;eexists;(split;[vm_compute;reflexivity|vm_compute;reflexivity]). Qed.
Definition YjK {F} root(s:state 64 F):Prop:=forall d e u,(d=getc \/d=warmb) ->reached root s d e ->reached d e setb u ->set_ok u.
  Lemma YlKy mark(root target:prog 64)(h:S):code h=Yi ->root_ok root=true ->prefix_target mark[]root=Some target ->excludes_site set_call(fun _=>true)target=true -> (forall c x f args b ls rt e d u,reached(before_mark mark root)h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->reached root h b(set_locals ls(dec_clock x)) -> (f=strlit "warm_address" /\d=warmb \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") /\d=getc) ->reached b(set_locals ls(dec_clock x))d e ->reached d e setb u ->set_ok u) ->YjK root h.
Proof.
intros C Ok T X All d e u Dd Rd Ru;apply andb_true_iff in Ok as[Ok1 Ok2].
assert(Site:exists f c x args b ls rt,lreach root h c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ (f=strlit "warm_address" /\d=warmb \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") /\d=getc) /\reached b(set_locals ls(dec_clock x))d e).
{ destruct Dd as[->| ->].
- destruct(Ykq get_mark YlKw YEM get_closed root h _ e C Ok2 Rd get_self)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exists f,c,x,args,b,ls,rt;split;[exact L|split;[exact Here|split;[exact En|split;[|exact In]]]].
right;split;[|reflexivity];apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;auto.
- destruct(Ykq warm_mark YlKv warm_safe warm_closed_all root h _ e C Ok1 Rd(proj1 warm_self))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exists f,c,x,args,b,ls,rt;split;[exact L|split;[exact Here|split;[exact En|split;[|exact In]]]].
left;split;[apply bool_decide_spec in N;exact N|reflexivity]. }
destruct Site as(f&c&x&args&b&ls&rt&L&Here&En&Kind&In).
assert(Inn:List.In f YlKt)by(destruct Kind as[(-> &_)|([->| ->] &_)];cbn;tauto).
destruct(YlK8 _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)].
- refine(All c' x f args b ls rt e d u A1 A2 En _ Kind In Ru).
exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here En).
- exfalso;pose proof(Y3j set_call set_call _(Y3k set_call set_call _ _ _ _ X Lv))as No.
rewrite(YvH YlKt _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact Inn|apply bool_decide_spec;reflexivity]))in No;discriminate No.
Qed.
Theorem YlKz input ctxt s0 k lower(x s:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->exists ow u ev rec,evaluate(Yz,s)=(ow,u) /\lower<=clock u/\mapped s/\YH ev/\w2n rec+104<=w2n ev/\YaB s ev rec/\ Y7 s/\YfS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Ybi s ev msg/\ YbW s msg 152/\YbW s msg 160.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late.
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
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
exists ow,u,ev,rec.
exact(conj eq_refl(conj Low(conj(path_mapped _ _ _ _ M Site)(conj Fr(conj Gap(conj(proj1 X)(conj Arena(conj Layout(conj Wl(conj W1 W2)))))))))).
Qed.
Theorem YlL0 {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(YgC op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Y7 s ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YjK(Yh(YgC op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(YgC op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(YlKI input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct YlKx as(O1&O2&O3&O4);destruct set_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target YgO[](Yh(YgC op))=Some t/\excludes_site set_call(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
assert(Ok:root_ok(Yh(YgC op))=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(YlKy YgO _ t h(proj1 Mh)Ok T X _).
intros c x f args b ls rt e d v At Here En Rb Kind In Ru.
pose proof(path_mapped _ _ _ _ Mh Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Root Rb)as Ab.
assert(Tx:lower<=clock x)by(pose proof(Late _ _ Rb)as Q;change(lower<=clock x-1)in Q;lia).
pose proof(Late _ _(reached_trans _ _ _ _ _ _ Rb In))as Te.
assert(Bd:b=bodyof f).
{ exact(Qch.entry_body x _ _ _ _ _(proj1 Mb:code x=Yi)En). }
destruct Kind as[(-> & ->)|([->| ->] & ->)].
- change(bodyof(strlit "warm_address"))with warmb in Bd;subst b.
assert(e=set_locals ls(dec_clock x))as ->by exact(Yp7 warmb _ e(proj2 warm_self)(proj1 warm_self)(proj1 Mb)In).
refine(YlKp _ v ev rec ev bs pl rows n bo arr tx log builder msg fence first Mb _ Ru).
exact(YlKi s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 Cbk c x args _ ls rt At Here En).
- change(bodyof(strlit "ext_code_of"))with extb in Bd;subst b.
refine(YlKr input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YTT input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Here En).
- change(bodyof(strlit "calculate_delegation_cost"))with costb in Bd;subst b.
refine(YlKs input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YTT input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Here En).
Qed.
Theorem YlL1 {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Y7 s ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YjK(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Yax op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(YklT input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct YlKx as(O1&O2&O3&O4);destruct set_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target Yb4[](Yh(Yax op))=Some t/\excludes_site set_call(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
assert(Ok:root_ok(Yh(Yax op))=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(YlKy Yb4 _ t h(proj1 Mh)Ok T X _).
intros c x f args b ls rt e d v At Here En Rb Kind In Ru.
pose proof(path_mapped _ _ _ _ Mh Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Root Rb)as Ab.
assert(Tx:lower<=clock x)by(pose proof(Late _ _ Rb)as Q;change(lower<=clock x-1)in Q;lia).
pose proof(Late _ _(reached_trans _ _ _ _ _ _ Rb In))as Te.
assert(Bd:b=bodyof f).
{ exact(Qch.entry_body x _ _ _ _ _(proj1 Mb:code x=Yi)En). }
destruct Kind as[(-> & ->)|([->| ->] & ->)].
- change(bodyof(strlit "warm_address"))with warmb in Bd;subst b.
assert(e=set_locals ls(dec_clock x))as ->by exact(Yp7 warmb _ e(proj2 warm_self)(proj1 warm_self)(proj1 Mb)In).
refine(YlKp _ v ev rec ev bs pl rows n bo arr tx log builder msg fence first Mb _ Ru).
exact(YlKj s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk c x args _ ls rt At Here En).
- change(bodyof(strlit "ext_code_of"))with extb in Bd;subst b.
refine(YlKr input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YX9 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Here En).
- change(bodyof(strlit "calculate_delegation_cost"))with costb in Bd;subst b.
refine(YlKs input ctxt s0 k _ e v lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te Ru).
exact(YX9 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Here En).
Qed.
Definition YlL2(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->YjK(bodyof f)h).
Lemma YlL3 op f k:(op=244 \/op=250) ->bodyof f=Yh(YgC op) ->YlL2 f k.
Proof.
intros Op B;unfold YlL2,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlKz input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(YlL0 input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Lemma YlL4 op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->YlL2 f k.
Proof.
intros Op B;unfold YlL2,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlKz input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(YlL1 input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Definition YGQ:list(funname*N):=[(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_staticcall",250)].
Lemma YlL5 a:List.In a YGQ ->List.In a YDg.
Proof. cbn;tauto. Qed.
Lemma YlL6:List.Forall(fun c=>YlL2(fst c)(snd c))YGQ.
Proof.
repeat constructor;cbn[fst snd].
- apply(YlL4 241);[now left|vm_compute;reflexivity].
- apply(YlL4 242);[now right|vm_compute;reflexivity].
- apply(YlL3 244);[now left|vm_compute;reflexivity].
- apply(YlL3 250);[now right|vm_compute;reflexivity].
Qed.
Theorem YlL7:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YGQ ->forall z,reached YR h(bodyof(fst c))z ->YjK(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->YjK(bodyof(fst c))h)_ YlL6)as All.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds(Yae _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(YtI start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Yhh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)(YlL5 _ I))as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YoH[f](Ym6 f)(Yof f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Yhh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(Ypx _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(YuX _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Q4b.
Module QdcU.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import Qc6 Qyh QJ QY QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import Qc6 QdW Qf5 QcL QGX QJl Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu Qc6 QcL QfM Ql7.
Import Qka QtJ QI3 Qfg QfM QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN Qdbv.
Import Qdbw.
Import Qdbv Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qdbi QdcK QdcL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcM QnM Qnr QTw.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition set_only_row:YbU:=(strlit "htab_set",([top;top;top],Yo2)).
Definition set_plan:list(mlstring*list rng):=[(strlit "get_code",[top;top]);(strlit "warm_address",[top])].
Definition set_table T X P:=fold_live lean_rate T X P 200 set_plan(set_only_row::low_high T X P).
Definition fee_or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition set_fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in(fee_or_zero(QiX.Ybu R(strlit "get_code") [top;top]),fee_or_zero(QiX.Ybu R(strlit "warm_address") [top]), (fee_or_zero(QiX.Ybu(low_high T X P) (strlit "get_code") [top;top]),fee_or_zero(QiX.Ybu(low_high T X P) (strlit "warm_address") [top])))).
Print set_fees.
Definition set_rows:list YbU:=Eval vm_compute in[(strlit "get_code",([top;top],fst(fst set_fees)));(strlit "warm_address",([top],snd(fst set_fees)))].
Definition same_rngs(a b:list rng):bool:=Nat.eqb(List.length a) (List.length b) &&List.forallb(fun p:rng*rng=>(fst(fst p)=?fst(snd p)) &&(snd(fst p)=?snd(snd p))) (List.combine a b).
Definition row_in(R:list YbU) (r:YbU):bool:=List.existsb(fun a:YbU=>YeA(fst a) (fst r) &&(same_rngs(fst(snd a)) (fst(snd r)) &&(snd(snd a)=?snd(snd r))))R.
Lemma same_rngs_eq a b:same_rngs a b=true ->a=b.
Proof.
unfold same_rngs;intro H;apply andb_true_iff in H as[L E];apply Nat.eqb_eq in L.
revert b L E;induction a as[|[x y]a IH];intros[|[z w]b]L E;try discriminate L;[reflexivity|].
cbn[List.combine List.forallb fst snd]in E;apply andb_true_iff in E as[E1 E2];apply andb_true_iff in E1 as[E1 E3].
apply N.eqb_eq in E1,E3;subst;f_equal;apply IH;[injection L as L;exact L|exact E2].
Qed.
Lemma row_in_in R r:row_in R r=true ->List.In r R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);destruct r as[f[k n]];cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(YdD g f)as[->|];[|discriminate E1];apply same_rngs_eq in E2;apply N.eqb_eq in E3;subst;exact I.
Qed.
Lemma set_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in List.forallb(row_in R)set_rows)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma set_row_holds:(forall u,reached root start setb u ->QWO.set_ok u) ->Ybx lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(Ykbq lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma set_table_hold:(forall u,reached root start setb u ->QWO.set_ok u) ->List.Forall(Ybx lean_rate root start) (set_table T op_loops P).
Proof.
intro Ok;unfold set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(set_row_holds Ok)|exact(low_high_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->Q4b.YjK root start ->List.Forall(Ybx lean_rate root start)set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(row_in_in _ _(proj1(List.forallb_forall _ _)set_checked a Ia))as Ra;cbv zeta beta in Ra.
intros ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code \/body=Yh guestFn_warm_address).
{ destruct Ia as[<-|[<-|[]]];cbn[fst]in D.
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "get_code")=Some(ps0,(Yh guestFn_get_code,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);left;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p|None=>body end) (eq_trans(eq_sym D)Dg)).
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "warm_address")=Some(ps0,(Yh guestFn_warm_address,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);right;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p|None=>body end) (eq_trans(eq_sym D)Dg)). }
refine(proj1(List.Forall_forall _ _)(set_table_hold body s _ _ _(fun u Ru=>Rd body s u Eb At Ru))a Ra ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
End QdcU.
Module QdcV.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QDP QGX QJl Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QlF QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL QfM Ql7.
Import QtJ QI3 Qfg QfM QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN Qdbv.
Import Qdbw.
Import Qdbv Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qdbi QdcK QdcL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcM QTw QnM Qim.
Import QdcU.
  Definition gao:=strlit "get_account_optional".
Definition call_names:list mlstring:=List.map strlit["get_account";"is_account_alive";"ext_code_of";"calculate_delegation_cost";"increment_nonce";"move_ether";"frame_prologue";"frame_start";"start_child";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition op_names:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition call_plan:=Eval vm_compute in List.filter(fun a:mlstring*list rng=>List.existsb(YeA(fst a))call_names) (List.app later_names(List.app YOw YFc)).
Definition read_rows T X P:=fold_live lean_rate T X P 200[(strlit "htab_get",[top;top])] (low_high T X P).
Definition or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition read_fees T X P R:=(or_zero(QiX.Ybu R(strlit "htab_get") [top;top]),or_zero(lwalk lean_rate T X P R 200[]YlJp),or_zero(lwalk lean_rate T X P R 200[]Yz0),or_zero(lwalk lean_rate T X P R 200[]Yhj),or_zero(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))).
Definition fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in read_fees T X P(read_rows T X P)).
Definition get_fee:=Eval vm_compute in fst(fst(fst(fst fees))).
Definition zero_fee:=Eval vm_compute in snd(fst(fst(fst fees))).
Definition test_fee:=Eval vm_compute in snd(fst(fst fees)).
Definition witness_fee:=Eval vm_compute in snd(fst fees).
Definition back_fee:=Eval vm_compute in snd fees.
Lemma fees_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_rows T X P in Yei(QiX.Ybu R(strlit "htab_get") [top;top])get_fee&&(Yei(lwalk lean_rate T X P R 200[]YlJp)zero_fee&&(Yei(lwalk lean_rate T X P R 200[]Yz0)test_fee&& (Yei(lwalk lean_rate T X P R 200[]Yhj)witness_fee&&Yei(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))back_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma five a b c d e:a&&(b&&(c&&(d&&e)))=true ->a=true/\b=true/\c=true/\d=true/\e=true.
Proof. destruct a,b,c,d,e;cbn;intro H;try discriminate H;auto 6. Qed.
Definition ready_fee:N:=Eval vm_compute in YpP zero_fee test_fee witness_fee back_fee.
Lemma ready_fee_is:YpP zero_fee test_fee witness_fee back_fee=ready_fee.
Proof. vm_compute;reflexivity. Qed.
Print ready_fee.
Definition call_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],ready_fee))::read_rows T X P).
Definition set_ops:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall"].
Definition set_call_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],ready_fee))::read_rows T X P)).
Definition plain_fee(R:list YbU)f:N:=or_zero(QiX.Ybu R f[]).
Definition call_rows:list YbU:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(YeA f)set_ops then Q else R)f)))op_names).
Print call_rows.
Definition has_row(R:list YbU)f n:bool:=List.existsb(fun a:YbU=>YeA(fst a)f&&(match fst(snd a)with[]=>true|_=>false end&&(snd(snd a)=?n)))R.
Lemma has_row_in R f n:has_row R f n=true ->List.In(f,([],n))R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(YdD g f)as[->|];[|discriminate E1];destruct l;[|discriminate E2];apply N.eqb_eq in E3;subst m;exact I.
Qed.
Lemma call_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.forallb(fun a:YbU=>List.existsb(YeA(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(YeA(fst a))set_ops then Q else R) (fst a) (snd(snd a))))call_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid set_rows YpP ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_rows_hold:List.Forall(Ybx lean_rate root start) (read_rows T op_loops P).
Proof. unfold read_rows;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_high_hold root start Given Pre Hot)]. Qed.
Lemma account_row:Ytv root start ->Ybx lean_rate root start(gao,([top],ready_fee)).
Proof.
intros Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K).
destruct(five _ _ _ _ _ fees_checked)as(Q1&Q2&Q3&Q4&Q5).
rewrite<-ready_fee_is.
exact(YlJw lean_rate ltac:(vm_compute;discriminate)root start bs pl rows n bo arr tx log builder msg fence first key T op_loops P(read_rows T op_loops P) (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot)read_rows_hold zero_fee(YeG _ _ Q2)test_fee witness_fee back_fee(YeG _ _ Q3) (YeG _ _ Q4) (YeG _ _ Q5)s K At M H).
Qed.
Lemma call_table_hold:Ytv root start ->List.Forall(Ybx lean_rate root start) (call_table T op_loops P).
Proof.
intro Rd;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(account_row Rd)|exact read_rows_hold].
Qed.
End Under.
End QdcV.
Module QdcW.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7 Qak.
Import Qgr QlF QAQ QaR QbY QY.
Import Qc6 QJ QY QyV QfM.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import Qka QU QMm QtJ.
Import Qc6 QdW Qf5 QcL QGX QJl Qn9 Qx8 Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QlF QaS QJ QY Qe3 Qap QhC QaR Qo8 Qag Qc6 Qm1 Qav.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY Qav Qag QaS.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker Qae.
Import Basic.
Import Qak Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QAD QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QY QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr QFu Qa3 QG8 QIE QKb QkB Qki QEt Qdu Qc6 QcL QfM QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 Qka QtJ QI3 QNJ Qfg Qak QfM QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN Qdbv.
Import Qdbw.
Import Qdbv Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qdbi QdcK QdcL QdcM QTw QnM Qim.
Import QdcU.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QKp QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qae Qak Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz Qan Qae QQ.
Import Parameters.
Import HostMemory.
Import QcQ Qat QT QU QQ QjH QJ QgS Qab QnN QN QaT QaL Qau Qkr QmN Qo9 Qae QTw QWX QW2 QAb Qnr QiX Qfc QdP Qak QwM.
Import QcK Qav QW5 Qra QCL Qxg QaC Qar Qag QnM QdcV QQz Qdc2 QyJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live.
  Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition leaf_name:=strlit "ws_account_leaf".
Definition witness_new T X P:=fold_live lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] ((leaf_name,([top],leaf_price))::read_rows T X P).
Definition slab_fee:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in or_zero(lwalk lean_rate T X P(witness_new T X P)200[]Yhj)).
Lemma slab_fee_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in Yei(lwalk lean_rate T X P(witness_new T X P)200[]Yhj)slab_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition start_step(l:list funname):list funname:=List.map fst(List.filter(fun it=>negb(List.forallb(fun k=>keeps_key k(fun f=>negb(in_list l f))(fst(snd(snd it))))Ymp))(functions guestAst)).
Definition start_writers:list funname:=Eval vm_compute in Nat.iter 12 start_step[].
Print start_writers.
Definition past_start(f:funname):bool:=negb(in_list start_writers f).
Lemma pins_closed:List.forallb(fun k=>List.forallb(entry_ok k past_start)(functions guestAst))Ymp=true.
Proof. vm_compute;reflexivity. Qed.
Lemma keys_run {F} (p:prog 64) (x y:state 64 F)r:code x=Yi ->List.forallb(fun k=>keeps_key k past_start p)Ymp=true ->evaluate(p,x)=(r,y) ->forall k,List.In k Ymp ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Proof.
intros Cx Ok E k I;pose proof(proj1(List.forallb_forall _ _)Ok k I)as Kp.
exact(Yap k past_start(proj1(List.forallb_forall _ _)pins_closed k I)(p,x)Cx Kp _ _ E).
Qed.
  Definition leaf_mark(p:prog 64):bool:=Ylo p leafb.
Definition leaf_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[leaf_name].
Definition leaf_safe f:=negb(in_list leaf_users f).
Lemma leaf_closed:forallb(YaG leaf_mark leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition ask_body:prog 64:=Yh guestFn_ws_get_account_optional.
Definition ask_rest:prog 64:=match ask_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma ask_shape:ask_body=DecCall(strlit "leaf")(Comb[One;One;One])leaf_name[Var Local(strlit "addr")]ask_rest/\ excludes_site leaf_mark leaf_safe ask_rest=true/\leaf_mark ask_body=false/\leaf_mark Yhj=false/\ excludes_site leaf_mark leaf_safe(panLang.Return(Var Local(strlit "a")))=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma leaf_root:forallb(YaG leaf_mark(in_list(Yob leafb)))(functions guestAst)=true/\ forallb(excludes_site leaf_mark(in_list(Yob leafb)))(YFZ leafb)=true/\forallb(in_list(Yob leafb))(ep_callees leafb)=true/\leaf_mark leafb=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma marks_keep:List.forallb(fun k=>keeps_key k past_start(mark_at "ts" 8))Ymp=true/\ List.forallb(fun k=>keeps_key k past_start(Yh guestFn_record_pre_state_read))Ymp=true.
Proof. split;vm_compute;reflexivity. Qed.
Section Read.
Context {F:Type}.
Local Abbreviation C:=lean_rate.
Lemma Rate:12<=C.
Proof. vm_compute;discriminate. Qed.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first key:word 64.
Local Abbreviation marks:=(@QnM.marks F bs pl rows n bo arr tx log builder msg fence first key).
Local Abbreviation get_fee:=QdUn.get_60.
Variables ws child nib:word 64.
Variable kinds:word 64 ->trie_block_kind.
Variable live:word 64 ->Prop.
Local Abbreviation slab:=(fun x:state 64 F=>slab_forest x ws bs child nib kinds live).
Variables(root:prog 64)(start:state 64 F).
Lemma get_frame_passes i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->Yl en=Yl s ->reached root start q en ->mapped en ->has_heap en ->YcR C en q b) ->YcR C s(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)(YF(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply Yxy;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlJl bs pl rows n bo arr tx log builder msg fence first d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(Y4q d))=Some(ValWord(Y2q bs tx d)))by(destruct(YlJk bs pl rows n bo arr tx log builder msg fence first key i s K);destruct d;assumption).
pose proof(Y8r s(strlit(Y4q d)) (Y2q bs tx d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold YrF in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(QdUn.YW0 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yzp s en hp row E Ready).
- intros en Cr Me He Keep;assert(Fr:Yl en=Yl s).
2:{ refine(Q en(marks_frame bs pl rows n bo arr tx log builder msg fence first key i s en K Fr _)Fr(reached_child _ _ _ _ _ _ At Cr)Me He).
unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K)). }
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(YwX st u v(proj1 M)E)end.
Qed.
  Lemma region_low(x:state 64 F)a:Yam x bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n ws ->w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88) /\YA(n2w 88)(w2n bs+80-88)a.
Proof.
intros _ Low L U;split;[left;left;right;right;right;right;right;split;reflexivity|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Low;lia.
Qed.
Lemma slab_frame(x y:state 64 F):slab x ->Yl y=Yl x ->slab y.
Proof.
intros S E;refine(slab_move x y _ _ _ _ _ _ S(fun k _=>f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E)(fun a _ _=>f_equal(fun st:state 64 F=>memory st a)E)).
Qed.
Lemma kept_slab(x y:state 64 F):globals y=globals x \/(forall k,List.In k Ymp ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Yam x bs pl rows n bo arr tx log builder msg fence first -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory y a=memory x a) ->slab x ->slab y.
Proof.
intros G Tb Keep Sl;pose proof Sl as(_&_&_&_&_&_&_&_&_&_&Fr&_).
refine(slab_move x y _ _ _ _ _ _ Sl _ _).
- destruct G as[G|G];[intros k _;now rewrite G|exact G].
- intros a L U;destruct(region_low x a Tb Fr L U)as(R&Cell);exact(Keep _ _ a R Cell).
Qed.
Lemma transaction_slab(x y:state 64 F):Yam x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Ya x(strlit "addr")key ->evaluate(mark_at "ts" 8,x)=(None,y) ->slab x ->slab y.
Proof.
intros Tb M A E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj1 marks_keep)E))Tb _ Sl).
exact(YfXp x y bs tx msg fence first _(Build_record_table 8 20 24 32)"addr" key Tb(or_introl eq_refl)M A E).
Qed.
Lemma block_slab(x y:state 64 F)rv:Yam x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return rv),y) ->slab x ->slab y.
Proof.
intros Tb M E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj2 marks_keep)E))Tb _ Sl).
exact(YfXq x y bs tx msg fence first _ rv Tb M E).
Qed.
Local Abbreviation deep:=(fun x:state 64 F=>YaK(w2n bs)(globals x)).
Lemma one_shot f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof. exact(one_argument key f body0 s body ls rt). Qed.
Lemma leaf_entry(u s:state 64 F):mapped u ->Ya u(strlit "addr")key ->reached Yhj u leafb s ->Yl s=Yl u/\Ya s(strlit "addr")key.
Proof.
intros M A At;destruct ask_shape as(Sh&Ex1&N1&N2&Ex2);destruct leaf_root as(L1&L2&L3&L4).
destruct(Qjl.step_call _ _ _ _ _ _ leaf_mark leafb s N2 L4 At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Cm.
pose proof(Qav.YaS _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals u)m))=Yi)Ex2 In)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot(strlit "ws_get_account_optional") (ask_body,One)u b ls rt ltac:(vm_compute;reflexivity)M A En)as(-> &Ax);cbn[fst]in In.
set(x:=set_locals ls(dec_clock u))in*.
assert(Mx:mapped x)by exact M.
rewrite Sh in In,N1.
destruct(Qjl.step_call _ _ _ _ _ _ leaf_mark leafb s N1 L4 In)as[(b&l1&r1&En1&In1)|(b&l1&r1&val&m&En1&Run&_&_&In1)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mx))as Cm.
pose proof(Qav.YaS _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals x)m))=Yi)Ex1 In1)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot leaf_name(leafb,Comb[One;One;One])x b l1 r1 ltac:(vm_compute;reflexivity)Mx Ax En1)as(-> &Ay);cbn[fst]in In1.
destruct(Ypx(Yob leafb)leafb _ leafb s L1 L2 L3(proj1 Mx:code(set_locals l1(dec_clock x))=Yi)In1 L4)as(_& ->).
split;[reflexivity|exact Ay].
Qed.
Lemma leaf_row(u:state 64 F):mapped u ->Ya u(strlit "addr")key ->slab u ->deep u ->Ybx C Yhj u(leaf_name,([top],leaf_price)).
Proof.
intros M A Sl(hp&Hp&Lo&Hi)ps body sh D s vs At Ms Hs _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi leaf_name=Some([(strlit "addr",One)],(leafb,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(leaf_entry u s M A At)as(Fr&As).
refine(Yst C s leafb leaf_price ltac:(vm_compute;reflexivity)Ms Hs _).
refine(leaf_forest_work s ws bs child nib kinds live hp key Ms(slab_frame u s Sl Fr)As _ Lo Hi).
unfold Yn;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))Fr:FLOOKUP(globals s)(strlit "heap_ptr")=_);exact Hp.
Qed.
Lemma record_step(en u:state 64 F)i:marks i en ->mapped en ->slab en ->evaluate(record_call,en)=(None,u) ->slab u/\deep u/\Ya u(strlit "addr")key.
Proof.
intros(Tb&Ph&A)M Sl E.
pose proof Tb as(hp&_&_&_&H&_&Lim&B1&B2&B3&B4&B5&_).
destruct(QiQ.call_none _ _ _ _ E)as(b&ls&rt&v&z&En&Run& ->).
destruct(one_shot(strlit "record_pre_state_read") (record_body,One)en b ls rt ltac:(vm_compute;reflexivity)M A En)as(Eb&_);cbn[fst]in Eb;subst b.
split;[|split;[|exact A]].
- refine(slab_frame z(set_locals(locals en)z)_ eq_refl).
refine(block_slab(set_locals ls(dec_clock en))z v _ M Run(slab_frame en _ Sl eq_refl)).
exact(Ycr en(set_locals ls(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tb).
- refine(YNG record_call en _(w2n bs)None(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)_ E I).
exists hp;split;[exact H|lia].
Qed.
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start Yhj u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->YcR C u Yhj slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(Ya9 Yhj u)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Ycq lean_rate Yhj u(Yeu few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:Ycu Qdbb.witness_rate Yhj u(QfM.Ybu Qdbe.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold Yhj u more_extras G2)as Ts.
pose proof(few_paid_hold Yhj u G2 P2 H2)as Ps.
refine(walk_alive C Yhj u T X P(witness_new T X P)Ts(op_loops_hold Yhj u)Ps _ Yhj slab_fee u(YeG _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply fold_live_ok;[exact Ts|apply op_loops_hold|exact Ps|constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold Yhj u G2 P2 H2)]].
Qed.
Lemma slab_lookup i d q b(s:state 64 F):marks(Some i)s ->slab s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d) (Seq Yz0 q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->slab en ->reached root start q en ->mapped en ->has_heap en ->YcR C en q b) ->YcR C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d) (Seq Yz0 q))) (1+(mark_fee+(YF(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K Sl At M H Q;destruct(five _ _ _ _ _ fees_checked)as(_&_&Q3&_&_).
apply Ykc;[exact(YlJo C Rate bs pl rows n bo arr tx log builder msg fence first key _ s K M H)|].
intros u E Hu;pose proof(YlJn C Rate bs pl rows n bo arr tx log builder msg fence first key i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
pose proof(transaction_slab s u(proj1 K)M(proj2(proj2 K))E Sl)as Su.
refine(get_frame_passes(after i)pair_shape d(Seq Yz0 q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Fr Ae Me He;apply Ykc.
{ exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ en(YeG _ _ Q3) (reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(slab_frame u en Su Fr) (reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Lemma pre_state_slab(s:state 64 F):marks(Some false)s ->slab s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->YcR C s(Yh guestFn_get_pre_state_account_optional)(pre_fee zero_fee test_fee slab_fee).
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K Sl At M H;unfold pre_program,pre_fee in*;rewrite Rg in*.
refine(slab_lookup false false(Seq record_call Yhj)_ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&Q2&_&_&_);apply Ykc.
{ exact(YlJq C Rate root start bs pl rows n bo arr tx log builder msg fence first key T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_(YeG _ _ Q2)None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros u E Hu;destruct(record_step en u None Ke Me Se E)as(Su&Du&Au).
exact(witness_alive u(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu Su Du Au).
Qed.
Theorem account_slab(s:state 64 F):marks(Some true)s ->slab s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->YcR C s(Yh guestFn_get_account_optional)(YpP zero_fee test_fee slab_fee back_fee).
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K Sl At M H;unfold YlJt,YpP in*;rewrite Rg in*.
refine(slab_lookup true true YlJs _ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&_&_&_&Q5);apply Yxy;[exact Me| |].
- intros body ls rt Enter.
destruct(one_shot(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(pre_state_slab _(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A) (slab_frame en _ Se eq_refl)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ z(YeG _ _ Q5) (reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
  Definition slab_read {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e/\slab_forest e ws bs child nib kinds live.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition slab_reads {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_read e.
Definition slab_account_fee:N:=Eval vm_compute in YpP zero_fee test_fee slab_fee back_fee.
Lemma slab_account_fee_is:YpP zero_fee test_fee slab_fee back_fee=slab_account_fee.
Proof. vm_compute;reflexivity. Qed.
Print slab_fee. Print ready_fee. Print slab_account_fee.
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qdbb.witness_rate root start(QfM.Ybu Qdbe.hot_layers) ->slab_reads root start ->Ybx lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&ws&child&nib&kinds&live&K&Sl).
rewrite<-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End QdcW.
Module QdcX.
Import Ql6.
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
Import Qat FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN QG Qa3.
Import Qrc Qo7 QcU Qgw Qpe Qah Qh0 Qe4 Qbr Qac QT QsI Qcs Qjg.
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
Import Qgp QbF QdP Qcw Qkm QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qcs QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QZ QT Qag Qjd Qaa Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QJ Qab Qoj Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qkv Qrq Qe4.
Import panSem.
Import Qwq Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qxl Qsb Qcv8 Qd76 QcF Qar.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qag Qah QQ QJ QN QG.
Import QdbM QdbN QaEU Qau Qar.
Import QdcW Qag QZ.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition code_db(start s:S0):Prop:=exists ws bs tab keys nodes order cap rows,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yj s ws 16=panSem.Word tab/\w2n ws+40<=w2n bs/\ Ydj start tab/\88<=w2n tab/\YlHB order cap<=w2n ws/\w2n tab+88<=w2n ws/\ YKO s tab keys nodes order cap rows.
Definition code_words(tab ws:word 64)(b:word 64)(n:N):Prop:=b=tab/\n=w2n ws+40-w2n tab.
Lemma code_words_clear(s:S0)ws tab:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n tab<=w2n ws ->Yf2(code_words tab ws)s.
Proof.
intros Ws Le v item Live p len(-> & ->)b n Seg.
destruct Live as(hp&_&_&_&_& (Name&_&_&Room&Ready)).
rewrite Ws in Name;injection Name as<-.
pose proof(QayG.YQK s hp item Ready b n Seg)as Up.
unfold YU;left;lia.
Qed.
Example code_pins:keeps_key(strlit "ws")past_start driver=true/\List.forallb(entry_ok(strlit "ws")past_start)(functions guestAst)=true/\ keeps_key(strlit "bs")past_start driver=true/\List.forallb(entry_ok(strlit "bs")past_start)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma code_db_step(start s x:S0):code_db start s ->memaddrs x=memaddrs s ->be x=be s ->FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall ws tab,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yj s ws 16=panSem.Word tab ->forall b len a,code_words tab ws b len ->YA b len a ->memory x a=memory s a) ->code_db start x.
Proof.
intros(ws&bs&tab&keys&nodes&order&cap&rows&Ws&Bs&C16&Room&Low&Lo&Top&Le&Index)Dom En Gw Gb Keep.
assert(K:forall a,w2n tab<=w2n a ->w2n a+8<=w2n ws+40 ->memory x a=memory s a).
{ intros a A B;refine(Keep ws tab Ws C16 tab _ a(conj eq_refl eq_refl)_);unfold YA;lia. }
exists ws,bs,tab,keys,nodes,order,cap,rows.
split;[rewrite Gw;exact Ws|split;[rewrite Gb;exact Bs|split]].
- unfold Yj in*;rewrite K;[exact C16|rewrite Yo by(pose proof(w2n_lt bs);lia);lia|rewrite Yo by(pose proof(w2n_lt bs);lia);lia].
- split;[exact Room|split;[exact Low|split;[exact Lo|split;[exact Top|split;[exact Le|]]]]].
refine(YlHC s x tab keys nodes order cap rows ws Index Top Dom En _);intros a A B;apply K;[exact A|lia].
Qed.
Theorem code_db_heads input ctxt s0 k c(s:S0):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbO start c ->Yq4 start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YmV s ->Yq6 s c ->code_db start s ->forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->c<clock x ->code_db start x.
Proof.
intros D start U P Seeds Heads At Low Open Meter Db x Pre On Late.
destruct(YlHA input ctxt s0 k c s D U P Seeds Heads At Low Open Meter)as(bs&Bs&Keep).
pose proof(Qcs.Yck s x Pre)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
destruct code_pins as(W1&W2&B1&B2).
refine(code_db_step start s x Db(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))(Qbj.reached_byte_order _ _ _ _ Rx) (proj2(Yaj(strlit "ws")past_start W2 _ _ _ _(proj1 Ms)W1 Rx))(proj2(Yaj(strlit "bs")past_start B2 _ _ _ _(proj1 Ms)B1 Rx))_).
intros ws tab Ws C16.
destruct Db as(ws' &bs' &tab' &keys&nodes&order&cap&rows&Ws' &Bs' &C16' &Room&Lo&Lo88&Top&Le&_).
rewrite Ws in Ws';injection Ws' as<-;rewrite C16 in C16';injection C16' as<-;rewrite Bs in Bs';injection Bs' as<-.
refine(Keep(code_words tab ws)_(code_words_clear s ws tab Ws ltac:(lia))x Pre On Late).
intros b len(-> & ->);split;[exact Lo|split;[exact Lo88|split;lia]].
Qed.
End QdcX.
Module QdcY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qaw QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que Qw9 Qb2 Qf3 QqQ QiG QwK Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeN QJ SiteTracker QG QQ QN QT QY Qaw Qai.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP QYP QYT Qku.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe Qk4 QdT QYH QBQ QcsZ Quo QsG Qc0 Qma QwN.
Import alist.
Import QeA Qaz Qdk Qdz QeO Qo4 QMV QRO QLg QoC.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ QY QaT Qau Qat Qab Qac QaP Qaw QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qev QoT Qc0 QbX QbV.
Import extra.
Import SiteTracker QbJ.
Import Qb2l Qp8 Qaw Qah QaJ Qdz QqP Qma Qvt QCW QeS Qab QiG QaN Qat QG QN QT QJ QQ Qac QY.
Import QHG Qak Qdk Qai QoT QbX Qc0 Qaz QbV Qcsc Qcsa Qcsh Qrv Qcsg QzE.
Import QctC Qcsv QEe Q7T QR1 QvO Qcsx QBQ Qzh QVT Qzg Qns Qmi Qcsu QaX QctD QzE.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QR1 QZq QEe QcvA QzE QYm.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qaw Qah QaJ QQ Qai QJ QoC QqQ QY QN QG Qak Qac Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QctD QctC Qns Qmi QcvB Qrv.
Import Qcsn Qcsh QFD QzS QbV QaJ QY.
Import Lia.
Import Ast HostMemory.
Import QcU QBQ Q9y QEe QVT QvO Q7T QcvD QcvE QET Quo Qma QqC Qc0 QsG.
Import Qw9 QiG QzE.
Import QbO Q1Q.
Import Qtm QPq Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QoT QOy QMq QoC QwN.
Import QrH QqQ.
Import QUE QDb Qcs8 Q6d Qcs3 Qcs6 Qcri QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh QcvB QcvC Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 Qai5 Qk4 Qbs QaI Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QG Qaz Qak QQ QY Qdk Qgj QaX Qac Qah QaT Qaw QeS QgU QaJ Qiy Qid QeA QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qo4 Qr3 Qfp Qfx Qao.
Import Qet QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ.
Import QaT.
Import Qr3.
Import QbJ QaX.
Import Qc0 Qo4 QaJ QN1 QZY Qb0z Qaw Qat QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qk4 Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF QbV Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qaw Qke QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QdT Qb2 QaI QT Qaz Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qet QRx QvN.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp Qhi Qhl Qj0 Qdk QBb Qah Qaw Qfp QTO Qf1 QbJ Qo4 QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab Qaz Qak.
Import Qao FrameIterationWork.
Import QY Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qc0 Qfq QKk QEz Qdr QDu QK5 QaN Qdk Qgj QeS QgU Qiy Qid QeA QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Qaw.
Import Q73 QbRb Qac Qah.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qaz Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak Qaz QqA Qht QaJ QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY QkI Qab Qac QgA QfJ QmF Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx QoT QqQ Qk4 QiG QbV QUK Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QQ QN QT QJ QaJ QeS Qev Qdr Qab Qaz Qdk Qdz QaP QEx Qau Qiq Qat QG QY Qai QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QRO QwN QeO QLg QdT QoC QMV Qc0 QbX QqP Qma QeA QTp.
Import QQ1 QcqF QwK QiG QcqB QcqC.
Import Qc0 QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi.
Import Qcpo Qsf QcvA QPS QcqA.
Import Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QSV QzZ Qtm QTp Qk4 QdDc Qab Qcsn Qcsh QcvB QcvC Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 QdE7 QdED QIH QJd QbV QdbK QdbL QdGW QdGY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbO start high.
  Theorem loop_code_seed init0:reached root start(Seq Yen YfA)init0 ->lower<=clock init0 ->exists b bo arr pl rows n bs cell,reached root start YaO b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ beacon_entered b lower/\ YHz start bo arr pl rows n bs cell/\ w2n cell+24<=w2n bs/\ low_count start b init0 bo arr pl rows n bs cell.
Proof.
intros Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U0 P0)as(U&P).
pose proof(Yab _ _ _ D)as B.
destruct(YK9 start init0 M Seen)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(Yts _ _ _ _ _ b init0 systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path Ylu(Seq Yen YfA)init0(Seq YjN Yoh)b)in Way.
destruct(Ywy Ylu _ init0 b YjN Yoh eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(ProofBatch0142.QSV.open_binding Ylu _ init0 bret(strlit "lasth")One YctU(Seq YCd Yjo)eq_refl Next)as(val1&Arg&Valid&More).
destruct(Ywy Ylu _ init0 _ YCd Yjo eq_refl More)as(h&Hash&History).
change(caller_path Ylu(Seq Yen YfA)init0(Seq YgE YhP)h)in History.
destruct(Ywy Ylu _ init0 h YgE YhP eq_refl History)as(t&Run&Tail).
assert(Rb:reached Ylm b Yoh bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Bh:reached Ylm b Yjo h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
pose proof(reached_trans _ _ _ _ _ _ At Bh)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(Cut0:clock init0<=clock t)by(exact(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
destruct history_call_is_system as(args&Args).
assert(Rc:reached QG.entry_call start YgE h).
{ eapply reached_child;[exact Rh|];change Yjo with(Seq YgE YhP);apply seq_left_run. }
destruct(YZl start h M Rc)as(b1&ret&B1&BeaconRun&_&FrameH&Th&_).
pose proof(Yfl start b b1(proj1 M)At B1)as<-.
assert(Origin:QUK.history_cache_origin b h args).
{ split;[exact Bh|split;[exact Args|exists ret;exact(conj BeaconRun(conj Th FrameH))]]. }
pose proof Run as Run1;rewrite Args in Run1.
destruct(YbM _ _ _ _ _ Run1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as Eq;subst pc.
set(sys:=set_locals ls(dec_clock h))in*.
assert(Entry:YxO args h sys)by(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl))).
assert(Rsys:reached QG.entry_call start sysbody sys).
{ eapply reached_child;[exact Rc|];rewrite Args;apply called_run with(rt:=rt);exists vs;split;[exact Vals|split;[exact Look|exact(Ykw _ _ _ _ Run1)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
change(clock init0<=clock mid)in Cut0.
assert(Fuel:clock h<>0)by exact(Ykw _ _ _ _ Run1).
destruct(history_entry_low input ctxt s0 k high D U0 P0 Seeds(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)b h args ls rt vs At Origin Rh Vals Look Fuel rv mid Body ltac:(lia))as(_&Entered&bo&arr&pl&rows&n&bs&cell& (Pl&Places&Sponge&Cat) &Ws&Bs&_&Cm).
pose proof Places as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(CellBs:w2n cell+24<=w2n bs)by(destruct(QdbK.witness_room input ctxt s0 k high D U0 P0 b cell bs At Ws Bs Entered)as(Room&_);lia).
assert(Mm:mapped mid)by exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)).
pose proof(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo mid(set_locals(locals h)mid)Mm eq_refl Cm)as Ct.
assert(Same:forall u v,mapped u/\low_count start b u bo arr pl rows n bs cell ->Yl v=Yl u ->mapped v/\low_count start b v bo arr pl rows n bs cell).
{ intros u v(Mu&Cu)E;split;[change(mapped(Yl v));now rewrite E|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo u v Mu E Cu)]. }
set(inv:=fun u:state 64 HostMemory.HostMemory=>mapped u/\low_count start b u bo arr pl rows n bs cell).
assert(Rt:reached QG.entry_call start YhP(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rh|];change Yjo with(Seq YgE YhP);apply seq_right_run;exact Run. }
assert(First:inv init0).
{ pose proof(path_mapped _ _ _ _ M Rt)as Mt.
destruct(Ywy Ylu _ init0 _ panLang.Skip _ eq_refl Tail)as(u0&Sk&Tail1).
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R1:reached QG.entry_call start(Seq fresh_tx_call(Seq Yrv Yww))(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rt|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(Ywy Ylu _ init0 _ fresh_tx_call(Seq Yrv Yww)eq_refl Tail1)as(v&Fresh&Tail2).
assert(FreshAt:reached QG.entry_call start fresh_tx_call(set_locals(locals h)mid))by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail2))as Tv.
pose proof(low_count_fresh start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M B U P _ v ltac:(lia)FreshAt Fresh Ct)as Cv.
assert(R2:reached QG.entry_call start(Seq Yrv Yww)v)by(eapply reached_child;[exact R1|apply seq_right_run;exact Fresh]).
pose proof(path_mapped _ _ _ _ M R2)as Mv.
destruct(Ywy Ylu _ init0 v Yrv Yww eq_refl Tail2)as(w&Anc&Tail3).
pose proof(low_count_ancestor start bo arr pl rows n bs cell b CellBs BoLo KeyLo v w Mv Anc Cv)as Cw.
pose proof(YI _ _ _ _ Anc Mv)as Mw.
change(Yww)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yen YfA)))in Tail3.
destruct(ProofBatch0142.QSV.open_binding Ylu _ init0 w _ _ _ _ eq_refl Tail3)as(v1&_&_&Tail4).
destruct(ProofBatch0142.QSV.open_binding Ylu _ init0 _ _ _ _ _ eq_refl Tail4)as(v2&_&_&Tail5).
assert(E:init0=set_var(strlit "i")v2(set_var(strlit "ptxs")v1 w)).
{ inversion Tail5;subst;first[reflexivity|match goal with H:Ylu _=false|- _=>vm_compute in H;discriminate H end]. }
exact(Same w init0(conj Mw Cw)(f_equal Yl E)). }
exists b,bo,arr,pl,rows,n,bs,cell;exact(conj At(conj Ws(conj Bs(conj Entered(conj(conj Places(ex_intro _ b(conj At Cat)))(conj CellBs(proj2 First))))))).
Qed.
End Loop.
End QdcY.
Module QdcZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa09 QeH Qaj QaNG QaNE Qnm QjW Qa1 Qax QU QN QT QQ QaO Qa2 QaS QdM QaEU QZ QdG Qad Qae.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0B Qa09 QeH.
Import Parameters SourceSemantics.
Import QQ QaO QaZ QZ QUo Qc8 QJ Qa0B QaND.
Import alignment.
Import Qad Qae QaEU Qbq QnF QaS Qdd Qa2 QaNK.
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
Import QN QT QU QQ QaEU QaEX Qa09 QdM QaO Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNE QaNG Qax Qae Qad Qa0B Qa2 QN QaZ.
Theorem YlL8 {F}(s t:state 64 F)tab cap total base st pad out a ret:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "cap")(n2w cap) ->Ya s(strlit "n")total ->Ya s(strlit "slice_arr")base ->2*w2n total+2<=cap<=4294967296 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->evaluate(Ya6E,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ memory t a=memory s a/\ exists keys nodes order,YaK(w2n order+(cap+1)*8)(globals t) /\YKO t tab keys nodes order cap(w2n total).
Proof.
intros M Hp Range Al Cp Nn Base Bounds St Pad Out As Ap S P O Lo Run.
rewrite YcQJ in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&mid&z&Args&Look&Call&Fill& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT. subst pc ls rt.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YcQN en mid tab(w2n total)cap v M Hp Range Al eq_refl eq_refl Bounds Call)as(-> & (keys&nodes&order&Index) &Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Ybcd en mid tab(n2w 32)(n2w cap)(ValWord tab) (proj1 M)Hp(proj2 Range)eq_refl eq_refl ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)as(ks&ns&os&frontier&Ks&Ns&Os&_&An&Ao&Front&_&Space).
rewrite Cap in Space.
assert(Layout:YdT mid tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_&_&L)|(pos&next&_&B&_)];[exact(proj1 L)|lia]. }
destruct Layout as(_&Low&_&_&_&_&_& [_ K] & [_ N0] &_& [_ O0]).
rewrite K in Ks;injection Ks as<-;rewrite N0 in Ns;injection Ns as<-;rewrite O0 in Os;injection Os as<-.
destruct(Ybe9 en mid tab(ValWord tab)M Hp(proj2 Range)Call)as(stop&Pstop&_&Limit).
unfold Yn in Front;rewrite Front in Pstop;injection Pstop as<-.
assert(Heap:YaK(w2n order+(cap+1)*8)(globals mid))by(exists frontier;auto).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in*.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Call M)).
assert(IndexB:YKO b tab keys nodes order cap 0)by(apply(Ybmr mid b tab keys nodes order cap 0 Index);reflexivity).
assert(Slot:forall k w,k<>strlit "t" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_htab_new)=true ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Check;exact(YbP k _(YbL k 6)_ Check en mid _(proj1 M)Call). }
destruct(YcQK b z tab keys nodes order cap total base st pad out a ret Mid IndexB(Slot(strlit "n")total ltac:(discriminate)Nn)ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) (Slot(strlit "slice_arr")base ltac:(discriminate)Base)ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)As Ap S P O Lo(proj1 Bounds)ltac:(change(cap<18446744073709551616);lia)Fill)as(Value&Saved&Final).
split;[exact Value|];split;[exact(eq_trans Saved(Old a Lo))|].
exists keys,nodes,order;split.
- change(YaK(w2n order+(cap+1)*8)(globals z)).
refine(Yql _(Ytj(w2n order+(cap+1)*8))YcQR _ _ _ b z _ Mid Heap Fill Logic.I).
+exact(Ypf YqS(@Yta(YaK(w2n order+(cap+1)*8))F) (@YDk(YaK(w2n order+(cap+1)*8))(Ytj(w2n order+(cap+1)*8))F)_ _(Ybcf(w2n order+(cap+1)*8))).
+vm_compute;reflexivity.
- apply(Ybmr z _ tab keys nodes order cap(w2n total)Final);reflexivity.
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
Import QN QT QU QQ QaEU QaEX Qa09 QdM QaO Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNE QaNG Qax Qae Qad Qa0B Qa2 QN QaZ QeH Qaj.
Theorem YlL9 {F}(s t:state 64 F)tab n base st pad out a ret:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ya s(strlit "slice_arr")base ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ memory t a=memory s a/\ exists cap keys nodes order,2*n+2<=cap<=4294967296/\ YaK(w2n order+(cap+1)*8)(globals t) /\YKO t tab keys nodes order cap n.
Proof.
intros M Hp Range Al Nn Small Base St Pad Out As Ap S P O Lo Run.
change(evaluate(Dec(strlit "cap")One(panLang.Const(n2w 4))(Seq YRg Ya6E),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YRg,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as ->_;exact(False_rect _(YfQ YRg eq_refl _ _ _ Loop)). }
rename Body into Tail.
assert(Slot:forall k w,k<>strlit "cap" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YcQM b mid n(Slot(strlit "n")_ ltac:(discriminate)Nn)ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Loop)as(cap&Cp&Bounds&Count).
pose proof(Ygj(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YRg eq_refl b mid None(proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Size:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);reflexivity).
destruct(YlL8 mid z tab cap(n2w n)base st pad out a ret(YI _ _ _ _ Loop M)ltac:(unfold Yn;rewrite G;exact Hp)Range Al Cp Count ltac:(unfold Ya;rewrite(Ybf(strlit "slice_arr")YRg eq_refl b mid None Loop Logic.I);exact(Slot(strlit "slice_arr")_ ltac:(discriminate)Base))ltac:(rewrite Size;exact Bounds)ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)ltac:(rewrite G;exact Out)As Ap S P O Lo Tail)as(V&Kept&keys&nodes&order&Floor&Idx).
split;[exact V|];split;[change(memory z a=memory s a);rewrite Kept,Mem;reflexivity|].
exists cap,keys,nodes,order;split;[exact Bounds|];rewrite Size in Idx;split;[exact Floor|].
apply(Ybmr z _ tab keys nodes order cap n Idx);reflexivity.
Qed.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0B Qa09 QeH.
Import Parameters SourceSemantics.
Import QQ QaO QaZ QZ QUo Qc8 QJ Qa0B QaND.
Import alignment.
Import Qad Qae QaEU.
Theorem YlLA {F}(s t:state 64 F)si off n tab st pad out a p ls rt ret:mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord tab/\memory t a=memory s a/\exists cap keys nodes order,2*n+2<=cap<=4294967296/\ YaK(w2n order+(cap+1)*8)(globals t) /\YKO t tab keys nodes order cap n.
Proof.
intros M Si Cell Small Hp Range Al St Pad Out As Ap S P O Lo(vs&Args&Look&Fuel)Run.
cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Ykf(strlit "si")off))as[arr|]eqn:A;[|discriminate Args].
destruct(Yhi _ _ _ A)as(base& ->).
destruct(eval s(Ykf(strlit "si")(off+8)))as[v|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yhi _ _ _ B)as(cnt& ->).
pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word cnt)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst p ls rt.
lazymatch type of Run with evaluate(_,?entry)=_=>set(en:=entry)in*end.
exact(YlL9 en t tab n base st pad out a ret M Hp Range Al eq_refl Small eq_refl St Pad Out As Ap S P O Lo Run).
Qed.
End QdcZ.
Module Qdca.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QQ Qaa QZ QJ QaND.
Import alignment.
Import QaNK QaNL Qbg QgX QaWC QdcZ QaS QaEX QaEU.
Definition YlLB {F}(s:state 64 F)high m:=exists tab keys nodes order cap,Ya s(strlit "codedb")tab/\ high<=w2n tab/\ YaK(w2n order+(cap+1)*8)(globals s) /\ YKO s tab keys nodes order cap m.
Theorem YlLC {F}(s u:state 64 F)si n m high st pad out p:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcQH(strlit "nodedb"))s p u ->Yd7 p=true ->exists z,YlLB z high m/\reached YcQV z p u/\mapped z/\Yse z high st pad out/\ (forall a,w2n si<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\ (forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc&ls&rt&ret&t&Site&Run&Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQU s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yo by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q&ls2&rt2&rv&last&Call&End&Tail).
destruct(YcQU b last si 56 m(w2n si)high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)as(Mz&Wz&Kept&Loc2).
eexists;split;[|split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split; [intros a L H;rewrite(Kept a L H);exact(Keep a L H)|intros k N C;rewrite(Loc2 k C);exact(Loc k N)]].
destruct Wb as((tab&fp&sp& (Hp&_) &Base&Limit&A&B&C&Al&_) & (hp&Ptr&Bound&Cap) &St&Pad&Out).
rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al.
destruct(YlLA b last si 56 m tab st pad out si q ls2 rt2 rv Mb Sib Code M1 Hp(conj Base Cap)Al St Pad Out As Ap S P O ltac:(lia)Call End)as(Eq&_&cap&keys&nodes&order&_&Floor&Ready).
exists tab,keys,nodes,order,cap;split.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite Eq;reflexivity.
- split;[exact Bound|];split;[exact Floor|].
apply(Ybmr last _ tab keys nodes order cap m Ready);reflexivity.
Qed.
End Qdca.
Module Qdcb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas Qad Qae QQ QN QT Qaz Qak QaY Qgu.
Open Scope N_scope.
Import QaX9 Qdca QU QdbN QaEU.
Theorem YlLD {F}(s t:state 64 F)hp high m:mapped s ->Y7 s ->Yn s hp ->w2n hp<=w2n Yy ->sourceBase<=high ->YlLB s high m ->evaluate(discard "state_init"YFD,s)=(None,t) ->exists tab keys nodes order cap,Ya s(strlit "codedb")tab/\ high<=w2n tab/\ YlHB order cap<=w2n hp/\ YKO t tab keys nodes order cap m.
Proof.
intros Map Arena Heap Limit Base(tab&keys&nodes&order&cap&Name&Low& (ptr&Hptr&Top&_) &Idx)Run.
unfold Yn in Heap;rewrite Heap in Hptr;injection Hptr as<-.
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&u&Args&Lookup&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock s))in Call.
destruct(Ycnv entry u hp ret Map Arena Heap Limit Call)as(Backed&Domain&Byte&Keep).
exists tab,keys,nodes,order,cap;split;[exact Name|];split;[exact Low|];split;[exact Top|].
change(YKO u tab keys nodes order cap m).
refine(YlHC s u tab keys nodes order cap m hp Idx Top Domain Byte _).
intros a L U;apply Keep;lia.
Qed.
End Qdcb.
Module Qdcc.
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
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad QaS QaD Qdx Qaa Qax Qag Qfw QaNM QaNP QaNQ Qas QaM Qa50.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaNM Qcx Qfw QaS QaT QaWV Qad QQ Qaa QaM Qax QaD QaZ QbJ QJ QT QN QaN Qag.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaWX QnX.
Lemma YlLE {F}(s t:state 64 F)ws a ret:mapped s ->YaK(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->a=(ws+n2w 16)%w ->w2n ws<=w2n Yy ->evaluate(YcQa,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M A Ws ->Hi Run.
assert(Offsets:forall off,off<40 ->w2n(ws+n2w off)%w=w2n ws+off)by(intros;apply Yo;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
rewrite witness_cache_initializer_shape in Run.
destruct(YaE(Store(YRp(strlit "ws")(n2w 24))(Var Local(strlit "root")))YclU s t ret eq_refl Run)as(u&Put&Rest).
destruct(Ybl _ _ _ _ Put)as(_&G).
rewrite(YcmI u t ws(ws+n2w 16)%w ret(YI _ _ _ _ Put M)ltac:(now rewrite G)ltac:(now rewrite G)ltac:(intro Eq;apply(f_equal w2n)in Eq;rewrite !Offsets in Eq by lia;lia)Rest).
exact(YsW s u _ _ _(w2n ws+24)M(YcmF s ws 24 Ws)ltac:(rewrite Offsets by lia;lia)Put(ws+n2w 16)%w ltac:(rewrite Offsets by lia;lia)).
Qed.
Lemma YlLF {F}(s t:state 64 F)a ptr ret:mapped s ->Y7 s ->sourceBase<=w2n a ->YaK(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ptr) ->a=(ptr+n2w 16)%w ->w2n ptr<=w2n Yy ->evaluate(root_binding,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M(hp&fp&sp&P&O)Base Floor Ws L Hi Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&mid&z&_&Look&Call&Body& ->).
assert(D:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in*end.
lazymatch type of Body with evaluate(_,?zz)=_=>set(b:=zz)in*end.
destruct Floor as(h&H&Fit&Cap);rewrite(proj1 P)in H;injection H as<-.
destruct(YcQj en mid hp fp sp v M P O Call)as(next&Hn&Ge&Top).
assert(Not:a<>(n2w 0+n2w 24)%w)by(intro Eq;rewrite Eq in Base;change(2701131776<=24)in Base;lia).
pose proof(YcQi en mid hp fp sp v a M P O Call Fit Not)as Saved.
destruct decoder_keeps_ws as(Closed&Check).
pose proof(Yap _ _ Closed(_,en) (proj1 M)Check _ _ Call)as G.
change(memory z a=memory s a);rewrite(YlLE b z ptr a ret(YI _ en _ _ Call M)ltac:(exists next;exact(conj Hn(conj(N.le_trans _ _ _ Fit Ge)Top)))ltac:(change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ptr));rewrite G;exact Ws)L Hi Body);exact Saved.
Qed.
End Qdcc.
Module Qdcd.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qae Qad QaD Qaa Qfw Qcm QaNM Qas QaM Qa50.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaNM Qfw Qcm QaT QaWV Qae Qad QQ Qaa QaH QaM QaD QbJ QJ QU QT QN QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaWX Qc8 Qdcc Qam.
Lemma YlLG {F} (s t:state 64 F)hp tab ret:mapped s ->Y7 s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "codedb")tab ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 16)%w=panSem.Word tab.
Proof.
intros M A Hp Base Hi Code Run.
destruct(YaE(Yl8(strlit "ws")40)_ s t ret eq_refl Run)as(u&Alloc&Tail).
destruct(Ytl s u _ 40 hp(proj1 M)Hp Hi eq_refl Alloc)as(Room&High&Al&G).
assert(Au:Y7 u)by(exact(Yami s u M A Alloc)).
change(evaluate((Seq(Store(YRp(strlit "ws")(n2w 0))(Var Local(strlit "nodedb"))) (Seq(Store(YRp(strlit "ws")(n2w 8))(Var Local(strlit "state_root"))) (Seq(Store(YRp(strlit "ws")(n2w 16))(Var Local(strlit "codedb")))root_binding))),u)=(Some(panSem.Return ret),t))in Tail.
destruct(YcY _ _ _ _ _ _ Tail)as(a&S0&Q0).
destruct(YcY _ _ _ _ _ _ Q0)as(b&S8&Q8).
destruct(YcY _ _ _ _ _ _ Q8)as(c&S16&Q16).
destruct(Ybl _ _ _ _ S0)as(L0&G0).
destruct(Ybl _ _ _ _ S8)as(L8&G8).
destruct(Ybl _ _ _ _ S16)as(_&G16).
assert(W:FLOOKUP(globals b)(strlit "ws")=Some(ValWord hp))by(rewrite G8,G0,G,!FLOOKUP_UPDATE;reflexivity).
assert(C:Ya b(strlit "codedb")tab)by(unfold Ya;rewrite L8,L0,(Yauj _ _ _ _ _ Alloc);exact Code).
pose proof(proj1(proj2(YbS b c _(Var Local(strlit "codedb"))_ tab(YcmF b hp 16 W)C S16)))as Stored.
pose proof(YI _ _ _ _ S16(YI _ _ _ _ S8(YI _ _ _ _ S0(YI _ _ _ _ Alloc M))))as Mc.
assert(Ac:Y7 c)by(destruct Au as(x&y&z&P&O);exists x,y,z;split;[unfold YaH;rewrite G16,G8,G0;exact P|exact O]).
assert(Addr:w2n(hp+n2w 16)%w=w2n hp+16)by(apply Yo;pose proof(w2n_lt(Yac hp(n2w 40)));lia).
rewrite(YlLF c t(hp+n2w 16)%w hp ret Mc Ac ltac:(lia)ltac:(exists(Yac hp(n2w 40));split;[rewrite G16,G8,G0,G,!FLOOKUP_UPDATE;reflexivity|lia])ltac:(rewrite G16;exact W)eq_refl Hi Q16);exact Stored.
Qed.
End Qdcd.
Module Qdce.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas Qad Qae QQ QN QT Qaz QaY Qgu.
Open Scope N_scope.
Import Qdca QdbN QaEU Qdcb Qdcd QZ QUo Qw4.
Local Opaque evaluate Yi.
Theorem YlLH {F}(s t:state 64 F)hp high m:mapped s ->Y7 s ->Yn s hp ->w2n hp<=w2n Yy ->sourceBase<=high ->high<=w2n hp ->YlLB s high m ->evaluate(discard "state_init"YFD,s)=(None,t) ->exists tab keys nodes order cap,Yj t hp 16=panSem.Word tab/\ high<=w2n tab/\ YlHB order cap<=w2n hp/\ YKO t tab keys nodes order cap m.
Proof.
intros M A Hp Top Low Bound Record Run.
destruct(YlLD s t hp high m M A Hp Top Low Record Run)as(tab&keys&nodes&order&cap&Name&Floor&End&Index).
exists tab,keys,nodes,order,cap;split;[|exact(conj Floor(conj End Index))].
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&u&Args&Lookup&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
cbn[YFD extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
destruct(eval s(Var Local(strlit "nodedb")))as[d|]in Args;[|discriminate Args].
destruct(eval s(Ykf(strlit "parent")32))as[h|]in Args;[|discriminate Args].
rewrite Name in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YlLG entry u hp tab ret M A Hp(N.le_trans _ _ _ Low Bound)Top eq_refl Call).
Qed.
End Qdce.
Module Qdcf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QVB QbOM QaX4 QZ QU QaNL QaNK Qbc Qaa Qbg QaY QQ QaWG QgX QJ Qgu QaWF QN QaWC QaW9 QaX7 QaND Qae QaVT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:Yse s low st pad out ->exists hp,Yn s hp/\sourceBase<=w2n hp<=w2n Yy/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Import Qdce Qdca QdcZ QdbN QaEU QaEX.
Definition YlLI {F}(s:state 64 F)ws high m:=exists tab keys nodes order cap,Yj s ws 16=panSem.Word tab/\high<=w2n tab/\w2n tab+88<=w2n ws/\ YlHB order cap<=w2n ws/\YKO s tab keys nodes order cap m.
Theorem YlLJ {F}(s u:state 64 F) (si descriptors st pad out:word 64)n m lo hi high p:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Yj s si 40=panSem.Word descriptors ->Yj s si 48=panSem.Word(n2w n) ->Yj s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YGk s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high -> (0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcQH(strlit "nodedb"))s p u ->Yd7 p=true ->exists finish ws bs,reached YcR0 finish p u/\code finish=Yi/\ FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\Yfxw finish ws bs lo hi/\YlLI finish ws high m.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(YclB s t si descriptors tab st pad out 40 n lo hi pc ls rt val M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcQU s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Frame;[exact Code| |];rewrite Yo by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(YclC b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2 codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run2 Mb).
pose proof(YcQT b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaT. }
rewrite state_setup_shape in R2.
destruct(Yckw(discard "state_init"YFD)YcR0 z p u eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish&Init&Rest).
destruct(setup_cache_bound z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs&Bs&Bound).
destruct(Ycnr z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en&last&hash&root&_&_&_&_&_&_&block&Forest&_).
destruct(Ycno finish hp block lo hi Forest)as(_&_&_&_&Ws&_).
assert(Record:YlLB z high m).
{ destruct(YlLA b t2 si 56 m codebase st pad out si pc2 ls2 rt2 codevalue Mb Sib Count SmallM Base CodeRange CodeAlign StB PadB OutB As Ap St Pad Out ltac:(lia)Entry2 Run2)as(Eq&_&cap&keys&nodes&order&_&Floor&Ready).
exists codebase,keys,nodes,order,cap;split.
- unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite Eq;reflexivity.
- split;[exact CodeHigh|];split;[exact Floor|].
apply(Ybmr t2 _ codebase keys nodes order cap m Ready);reflexivity. }
destruct(YlLH z finish hp high m Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)HpHigh Record Init)as(db&keys&nodes&order&cap&Cell&Low&Top&Index).
exists finish,hp,bs;split;[exact Rest|split;[exact(proj1(YI _ _ _ _ Init Mz))|]].
split;[exact Bs|split;[exact Ws|split;[exact Bound|]]].
exists db,keys,nodes,order,cap;split;[exact Cell|split;[exact Low|split;[|exact(conj Top Index)]]].
assert(Range:YmQ db nodes order cap).
{ destruct Index as[(_&_&Layout)|(pos&next& (Layout&_) &_)];exact(proj1(proj1 Layout)). }
destruct Range as(L&H&_);unfold YlHB in Top;lia.
Qed.
End Qdcf.
Module Qdcg.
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
Import QZ QaNK QaVK Qan Qaa Qah Qa8 Qbg Qbo QaVm QQ QJ QN QaWB QaVs QaVt QaWD QaoC QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import Qdcf Qdca QU.
Theorem YlLK input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists ws bs si pl m,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\ Ya u(strlit "si")si/\memory u si=Word pl/\ YlLI u ws(w2n pl)m.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd7 YeB=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yci3 HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YdsL input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YckQ b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yse v(w2n fin)Yc2 Yc1 out)by(unfold Yse;change(Yse b(w2n fin)Yc2 Yc1 out);unfold Yse;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YckS v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycl4 h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(YckE b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(YlLJ db u si arr Yc2 Yc1 out count m lo(w2n si) (w2n fin)YeB Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(finish&ws&bs&Route&Code&Bs&Ws&Bound&Index).
pose proof(Ycl7 finish u Code Route)as Equal;subst finish.
destruct(YlLC db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&_&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycl6 z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycl7 last u(proj1 Ml)Rest)as ->.
exists ws,bs,si,pl,m;split;[exact Bs|split;[exact Ws|split]].
- unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb.
- split.
+rewrite Kl by lia;rewrite Kz by lia;rewrite Slots by lia;exact Obj.
+destruct Index as(tab&keys&nodes&order&cap&Cell&Low&Layout).
exists tab,keys,nodes,order,cap;exact(conj Cell(conj(N.le_trans _ _ _ ltac:(exact(N.le_trans _ _ _(N.le_add_r _ _)Size))Low)Layout)).
Qed.
End Qdcg.
Module Qdch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qah Qgo QaX QQ Qac QaZA QJ QaWV QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import Qdcf Qdcg QdbN QafT Qb1o QdDv QU QZ.
Lemma YlLL {F}(s t:state 64 F)ws high m:YlLI s ws high m ->memaddrs t=memaddrs s ->be t=be s ->Yj t ws 16=Yj s ws 16 -> (forall a,high<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->YlLI t ws high m.
Proof.
intros(tab&keys&nodes&order&cap&Cell&Low&Gap&Top&Index)Dom Byte Eq Keep.
exists tab,keys,nodes,order,cap;rewrite Eq;split;[exact Cell|split;[exact Low|split;[exact Gap|split;[exact Top|]]]].
refine(YlHC _ _ _ _ _ _ _ _ ws Index Top Dom Byte _).
intros a L U;apply Keep;lia.
Qed.
Theorem YlLM input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyb h ->exists ws bs pl m,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) /\ FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\ Yk3d start pl/\YlLI h ws(w2n pl)m.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeO _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YlLK input ctxt s0 k st D Origin)as(ws&bs&si&pl&m&B&W&Si&Obj&Index).
destruct(YehC input ctxt s0 k st D Origin)as(i&payload&bs1&Si1&O&P&_&_&Rows).
pose proof Rows as(_&arr1&n1&Arr1&Count1&Bound1&_).
destruct(header_binding_scan_data st h payload arr1 n1(proj1 Ms)P Arr1 Count1 ltac:(lia)Route)as(_&Mem&Gl&Dom&Byte&Loc).
exists ws,bs,pl,m;rewrite Gl;split;[exact W|split;[exact B|split]].
- exists h,si;split;[exact Site|split;[unfold Ya;rewrite Loc;exact Si|rewrite Mem;exact Obj]].
- apply(YlLL st h ws(w2n pl)m Index Dom Byte);intros;unfold Yj;rewrite Mem;reflexivity.
Qed.
End Qdch.
Module Qdci.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qcx QQ Qas Qae Qad Qau QJ QN QT Qaz Qa8 Qdk QG Qaf Qac Qah Qak QaX QeA Qcz Qab Qbj Qa7 QZ Qaw QAp Qlh Qav QaX4 Qw3 Qb0.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import Qoh Qhb QaX4 QT Qag QgL QU Qav QaoE QaJ Qip QaoF Qbo Qai Qec Qdh Qaf QJ Qb0 Qw3 QaoB Qix QN Qau QG QcG QeS Qae Qak Qad Qcx.
Import lemmas.
Import QbM Qg7 Qbnn Qoh QgL Qa8 QiF QiE Q8I Qia Qlh QAp Qdk QaoG QaY6 Qaz QaD Qbnp Qcz Qby Qiy QhW Qdd Qbp QeA Qdh Qaf Qak QhV Qbnq Qb7 QaY9 QbX Qbj QaZH Qcj QcG QiR Qas Qbnr Qhb Qbno Qb2 Qiu Qhw QaX4 QT Qag Qaw Qav Qah QaJ QRa Qbo Qfq QbE QQ Qac Qai QJ Qb0 QaS Qw3 Qf3 QY QN Qau QG QnX QeS Qae Qad Qcx QaoF QdDu QdDv.
Open Scope N_scope.
Import QdDw Qdch Qdcf QbM Qaa.
Import KeyHeaderWitnessWorkspace.
Definition YdFL {F}(s:state 64 F)ws hi:=exists m,YlLI s ws hi m.
Lemma YlLN {F}(s t:state 64 F)ws hi hp item:YbY s hp ws item ->YdFL s ws hi ->memaddrs t=memaddrs s ->be t=be s -> (forall a,hi<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YdFL t ws hi.
Proof.
intros(_&_&_&Earlier&Ready)(m&Place)Dom Byte K.
pose proof Place as(tab&keys&nodes&order&cap&_&L&H&_).
assert(Header:YV item(Yq item)88)by(left;auto).
pose proof(proj2(Ydn s hp item _ _ Ready Header));exists m.
apply(YlLL s t ws hi m Place Dom Byte).
- unfold Yj;apply K;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros;apply K;lia.
Qed.
Module KeyBeaconConstructorPlacement.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem constructor_cache_placement input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\ reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\w2n hp<=w2n Yy/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\YbY out hp ws item/\Ycz out hp/\ Ych out ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd out ws bs lo hi/\YdFL out ws hi/\Yn1 start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(YcoE input ctxt s0 k sys D Sys)as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low& (High&KeyFloor) &Forest&Registry).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yi)by exact(YJ _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya4 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygh,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaS _ _(proj1 header_excludes_system)Ygh(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup; [injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(Ygh,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main end.
assert(At:reached QG.entry_call start Ygh en)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(Yay _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(YdsK input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(Ygh,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(YcoW input ctxt s0 k en last hdr si pl arr n ret lower D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(Ycz last hp).
exact(Yqe last last hdr hp BlockTable(proj1 Span)eq_refl eq_refl(fun _ _ _=>eq_refl)).
*split.
{ destruct(header_cache_placement input ctxt s0 k h D Site ws bs(proj1 Cache)Bs)as(l&r&Min&Placed).
exists l,r;split;[exact Min|].
pose proof Cache as(_& (_&Slot) &_&Gap&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as Space.
apply(YrD h out ws bs l r(Yq item)Placed Slot Gap).
intros a LowA HighA;exact(Keep a ltac:(lia)ltac:(lia)). }
exists lo,hi;split;[exact(conj(conj Low High)KeyFloor)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
split.
{ destruct(YlLM input ctxt s0 k h D Site)as(wx&bx&px&mx&WX&_&OriginP&IX).
rewrite(proj1 Cache)in WX;injection WX as<-.
rewrite(proj2 KeyFloor px OriginP)in IX.
exact(YlLN en last ws hi hdr item Cache(ex_intro _ mx IX)Domain Endian Keep). }
change(Yn1 start last ws lo hi).
exact(YH6 start en last ws lo hi Registry Domain Endian(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End KeyBeaconConstructorPlacement.
Import KeyBeaconConstructorPlacement.
Module KeyBeaconVersionedPlacement.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma placed_cache_frame {F}(s t:state 64 F)hp ws bs item:YbY s hp ws item ->Ych s ws bs -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ych t ws bs.
Proof.
intros(_& (_&Slot) &_&Gap&Ready)(lo&hi&Min&Placed)Keep.
exists lo,hi;split;[exact Min|].
apply(YrD s t ws bs lo hi(Yq item)Placed Slot Gap).
pose proof(proj2(Ydn s hp item(Yq item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
intros a L U;apply Keep;lia.
Qed.
Local Example constructor_hash_shape:QgL.constructor_tail=Seq Skip YpZ.
Proof. vm_compute;reflexivity. Qed.
Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):reached QgL.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->reached YpZ s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya4 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<-;exact Tail end.
Qed.
Local Example hash_prefix_retains_witness_pointer:keeps_key(strlit "ws")Ynm YpZ=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:keeps_key(strlit "bs")Ydu YpZ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_versioned input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yr3 t/\ reached Yr3 t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\YbY t hp ws item/\Ycz t hp/\ Ych t ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd t ws bs lo hi/\YdFL t ws hi/\Yn1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(constructor_cache_placement input ctxt s0 k sys lower D Sys Cut Prior Saved)as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&CI&Registry).
assert(At:reached QG.entry_call start YpZ out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(Ycqc start out sys hp lower M(Yab _ _ _ D)At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ C hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YzS out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yqe t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame out t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Y2R out t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YUM _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
split;[apply(YlLN out t ws hi hp item Cache CI Dom Byte);intros;apply Keep;pose proof(proj1 Registry);lia|].
refine(YH6 start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
Local Example versioned_prefix_retains_witness_pointer:keeps_key(strlit "ws")Ynm Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:keeps_key(strlit "bs")Ydu Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_validation input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yno t/\ reached Yno t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\YbY t hp ws item/\Ycz t hp/\ Ych t ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd t ws bs lo hi/\YdFL t ws hi/\Yn1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(placed_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&CI&Registry).
destruct(Ycqf start b sys hp M Vvh End Ab(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YJ _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ C versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YzS b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yqe t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame b t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Y2R b t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YUM _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
split;[apply(YlLN b t ws hi hp item Cache CI Dom Byte);intros;apply Keep;pose proof(proj1 Registry);lia|].
refine(YH6 start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End KeyBeaconVersionedPlacement.
Import KeyBeaconVersionedPlacement.
Module KeyBeaconValidationPlacement.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example validation_digit_observer:YdsG(YkW "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example validation_digit_mark:YkW "validate_header" Yno=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_environment input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start Yox out/\ reached Yox out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\ YbY out hp ws item/\ Ycz out hp/\ Ych out ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd out ws bs lo hi/\YdFL out ws hi/\Yn1 start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yab _ _ _ D)as Base.
destruct(placed_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&CI&Registry).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YdsI start s(YkW "validate_header")Yno M Base(YG6 _ _ D)validation_digit_observer validation_digit_mark Visit)as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yn in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycqt start s M Base Visit)as Scratch.
change(reached(Seq YIN Yox)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaS _ _(proj1 header_excludes_system)YIN _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIN,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxF,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxF en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(Ykw _ _ _ _ Normal). }
pose proof(Ycsq start en digits M At W)as Writes.
destruct(YdsQ en mid _ fp sp digits ws bs item lo hi rv Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
pose proof(YUM _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
split.
{ apply(placed_cache_frame s mid _ ws bs item Cache Placed).
intros a L U;apply Keep;lia. }
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[apply(YlLN en mid ws hi h item Cache CI Domain Byte);intros;apply Keep;lia|].
change(Yn1 start mid ws lo hi).
refine(YH6 start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End KeyBeaconValidationPlacement.
Import KeyBeaconValidationPlacement.
Module KeyBeaconExecutePlacement.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example environment_keeps_witness_pointer:keeps_key(strlit "ws")Ynm(before_mark(YkW "execute_block")Yox)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_execute_suffix input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yzg t/\ reached Yzg t(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn t hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\ YbY t hp ws item/\ Ycz t hp/\ Ych t ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd t ws bs lo hi/\YdFL t ws hi/\Yn1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yab _ _ _ D)as Base.
destruct(placed_cache_at_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&CI&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Ycsu start s lower M Base Prior Saved Visit ltac:(pose proof(Yay _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycss _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdG _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaK(w2n h)(globals t)).
{ rewrite<-G;refine(Yql _(Ytj _)_(YbJE _) (before_mark(YkW "execute_block")Yox)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(YkW "execute_block")Yox,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycp8 s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YzS s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(Yqe s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+split;[exact(placed_cache_frame s t h ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
*exact(Y2R s t ws bs h lo hi Forest(proj1 P) (ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(YUM _ _ _ _ Cache)as Fit.
split;[apply(YlLN s t ws hi h item Cache CI Dom Byte);intros;apply Keep;lia|].
exact(YH6 start s t ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
Theorem placed_cache_at_execute_body input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en hp ws bs item,reached QG.entry_call start Yi5 en/\ reached Yi5 en(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn en hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\ YbY en hp ws item/\ Ycz en hp/\ Ych en ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd en ws bs lo hi/\YdFL en ws hi/\Yn1 start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(placed_cache_at_execute_suffix input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq YoY Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi5,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaS _ _(proj1 header_excludes_system)Yauo _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End KeyBeaconExecutePlacement.
Import KeyBeaconExecutePlacement.
Module KeyBeaconBuilderPlacement.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example execute_block_keeps_witness_pointer:keeps_key(strlit "ws")Ynm Yi5=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_builder input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YvR b/\ reached YvR b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya5 start ws/\ YbY b hp ws item/\ YJA b bo bo/\ Ych b ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd b ws bs lo hi/\YdFL b ws hi/\Yn1 start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yab _ _ _ D)as Base.
destruct(placed_cache_at_execute_body input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&CI&Registry).
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya4 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yn s hp)in H.
change(YbY s hp ws item)in Cache.
change(Ycz s hp)in Tab.
change(Yn1 start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached Yi5 en Yas s)by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:Y7 s).
{ eapply(Yld Yig start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq YtA(Seq Yqt YsF))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya4 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YtA _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)Yqt _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(YtA,s)=(None,?mid),Clear:evaluate(Yqt,?mid)=(None,?out) |- _=>set(output:=out)in*;destruct(Yct9 s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)as(Out&Room&Pa&Oa&KeepTable);destruct(Ycwm s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)as(_&BsClear&KeepClear)end.
assert(Ready:YJA output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yac bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached Yi5 en YsF output)by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(Ycwl _ output sys bo bo Mo Ready R4)as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YzS s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
split;[exact(placed_cache_frame s b bo ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaK(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(now rewrite BsFactory,BsClear).
exact(Y2R s b ws bs bo lo hi Forest(proj1 P)Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(YUM _ _ _ _ Cache)as Fit.
split;[apply(YlLN s b ws hi bo item Cache CI Dom Byte);intros;apply Keep;lia|].
exact(YH6 start s b ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End KeyBeaconBuilderPlacement.
Import KeyBeaconBuilderPlacement.
Module KeyBeaconSystemPlacement.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.
Local Example builder_prefix_keeps_witness_pointer:keeps_key(strlit "ws")Ynm YvR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_beacon input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya5 start ws/\ YbY b hp ws item/\ YJA b bo bo/\ YT3 b(w2n bo+88) /\ Ych b ws bs/\ (exists lo hi,Y95 start lo hi/\Ysd b ws bs lo hi/\YdFL b ws hi/\Yn1 start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(placed_cache_at_builder input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&Placed&fLo&fHi&WitnessLow&Forest&CI&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YctH start s lower M(Yab _ _ _ D)Prior Saved Visit ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YOZ _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YOZ,s)=(None,?st)|-_=>set(b:=st)in*;pose proof(YctI s b bo bo Ms A Layout Run)as Out;destruct(Ycwp s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(Regions&lo&Low&_&BsKeep&Keep);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached YvR s YaO b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yn in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YzS s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+split.
{ apply(placed_cache_frame s b hp ws bs item Cache Placed);intros a L U;apply Keep;lia. }
exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaK(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Y2R s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(YUM _ _ _ _ Cache)as Fit.
split;[apply(YlLN s b ws fHi hp item Cache CI Dom Byte);intros;apply Keep;lia|].
exact(YH6 start s b ws fLo fHi Registry Dom Byte(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End KeyBeaconSystemPlacement.
Import KeyBeaconSystemPlacement.
End Qdci.
Module Qdcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QQ Qau QJ QT QG Qah QaX Qab Qa7 Qan Qw3.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT QaoF Qai QJ Qw3 Qau QG.
Import lemmas.
Import Qbnn Qbnp QbX Qb2 QT Qah Qfq QQ Qai QJ Qw3 QY Qau QG QaoF QdDu QdDv.
Open Scope N_scope.
Import QdDz Qdcf Qdci Qk4.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YlLO input ctxt s0 k b sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body sys ->lower<=clock sys ->exists ws bs lo hi,YdFL b ws hi/\FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\w2n ws+128<=w2n bs/\w2n YG<=lo/\w2n YG+16<=hi/\hi<=w2n ws/\ Yn1 start b ws lo hi/\(forall a,hi<=w2n a ->Yk3j start a) /\forall pl,Yk3d start pl ->hi<=w2n pl.
Proof.
intros D start U P Rb First Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Qdci.KeyBeaconSystemPlacement.placed_cache_at_beacon input ctxt s0 k sys lower D(reached_trans _ _ _ _ _ _ Rb First)Time U P)as(b1&hp&ws&bs&bo&item&Rb1&_&_&_&Bs&Older&Works&Cache&_&_&_&lo&hi& ((Lo&Hi) &Key) &Forest&CI&Layout).
pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
assert(Room:w2n ws+128<=w2n bs).
{ pose proof Cache as(_&_&_&Gap&_).
pose proof(Older(Yq item)88 ltac:(left;split;reflexivity));lia. }
exists ws,bs,lo,hi;split;[exact CI|];split;[exact(proj1 Cache)|split;[exact Bs|split;[exact Room|split;[lia|split;[exact Hi|split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Layout|split;[|intros pl O;pose proof(proj2 Key pl O);lia]]]]]]]].
destruct Layout as(_&_&Digits&Nib&_).
intros a A;split;[|intros pl O;pose proof(proj2 Key pl O);lia].
split;[lia|split;[|split]].
- intros nib N;pose proof(Nib nib N);lia.
- intros kb K;pose proof(proj1 Key kb K);lia.
- intros d H;pose proof(Digits d H);lia.
Qed.
End Qdcj.
Module Qdck.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qau QJ QT QG QaX Qab Qa7 QZ Qan.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT QaoF Qai QJ Qau QG.
Import lemmas.
Import Qbnn Qbnp QbX Qb2 QT Qfq Qai QJ Qau QG QaoF QdDu QdDv.
Open Scope N_scope.
Import QdDz QdcX Qdcf Qdci.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdcj QdbK Qdch Qaa.
Theorem code_after_beacon input ctxt s0 k b sys lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body sys ->lower<=clock sys ->memaddrs t=memaddrs b ->be t=be b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals b)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals b)(strlit "bs") ->QdbK.low_kept start cell b t ->code_db start t.
Proof.
intros D start U P Rb First Time Dom Byte Cell W B Keep.
destruct(YlLO input ctxt s0 k b sys lower D U P Rb First Time)as(ws&bs&lo&hi& (rows&CI) &Ws&Bs&Room&_&Hi&Here&_&Spot&_).
rewrite Ws in Cell;injection Cell as<-.
assert(Next:YlLI t ws hi rows).
{ apply(YlLL b t ws hi rows CI Dom Byte).
- unfold Yj;apply Keep;[apply Spot|];rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
- intros a L H;apply Keep;[exact(Spot a L)|lia]. }
destruct Next as(tab&keys&nodes&order&cap&Link&Low&Gap&Top&Index).
exists ws,bs,tab,keys,nodes,order,cap,rows.
split;[now rewrite W|split;[now rewrite B|split;[exact Link|split;[lia|]]]].
split;[exact(proj1(Spot tab Low))|split;[|exact(conj Top(conj Gap Index))]].
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qdck.
Module Qdcl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qac Qag Qbx Qev Qay QkZ Que QfD Qw9 QeB Qb2 Qf3 Qar QZ Qcb QiG QwK Qkg QbM Qa7 Qau QaT Q1R Qcy Qcv QA1 QFP Q2u Qlj.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeN Qnv QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qb7 QZ Qan Qgs Qag QbX Qak Qac Qcm Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT Qku.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF QA1 QDa Q2t Qpb.
Import QaC Qat QHn QaE Qv8 QjQ Ql9 QaD QbO Qfn Qbs Q1w QTd Qdc QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa8 QaW Q3b QjK QcF QjA QgW QfR QYW Q3H QYO Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI Q46 Qzm Qpl QEB Qd1 Qbg Q5s Q4x QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QMo QUJ Qlf QFm QF6 QJq Q2V QYm QR1 QZq Q58 QEe QtM QH3 Qk4 QdT QYH QBQ QcsZ QcG6 Qcy QIW Qa4 QLp QR7 Quo QsG Qc0 Qma QwN QHv.
Import alist.
Import QeA Qaz Qdk Qdz QeO Qo4 QRO QoC.
Import words alignment.
Import QI9 Qdr Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbM Qcy QaT Qau Qar Qay Qat QZ Qab QU Qac QcQ QaP Qaw QT QaJ QTL.
Import Q7R Q6X QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qnv Qku Q8x Q8y QHG QiG Qpl Qev Q0d Q5N QcG3 QoT Qlj Qc0 QbX Qcb Q8z Qgs Qag QeB Qa8 QcG5 Q69 Qfn QjN QaW.
Import extra.
Import Qb2q Qb30 Q47 SiteTracker QbJ Qb7.
Import Qb31 QIY Qb32 QXx QcF3 Q8z Qag QeB Qa8 QRv Qb2l QcEv QbXZ Qp8 QU Qaw Qah QaJ Qdz QqP Qma Qvt QCW QZ QeS Qab QiG QaN QeC Qa4 QjN Qdc Qbt QbT Qat QG QN QT QJ Qaf QQ Qac QY QaW Qae.
Import QHG Qak Qol Qcb QaD Qdk Qai QcFF QcFE Qb35 QcEz QcFd QcG6 QcG3 QcEs QoT QbX Qc0 Qaz QcEj Qgs QaV Qbg QcG5 Qlj Q0d QTL Qcy QcGN Qcsb Qcsc Qcsd Qcsa Qcsh Qcsm Qrv Qcsg QzE Qsb.
Import QgN QeF QRf QIW QcC Qvb QctC Qcsv QEe Q7T QR1 QvO Qcsx QBQ Qzh QVT Qzg Qns Qlz Qmi QfD Qcsu QAM QaX QctD QaE Qsb Qar QcsX QzE QR7.
Import QcC QIW Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QMo QUJ Qlf QFm QF6 QJq Q2V QR1 QZq QcsY QEe QcvA QfR QR7 QzE QYm.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QaD Qgs QZ Qag Qaw Qah QaJ QQ Qai Qaf QJ QoC QY QN QG Qak Qac Qcsa Que Qcsd QBQ Qcsc QFm Qzm Qvb QcXY QzE QEe QVT Qcsv QR1 QvO QYm QaC.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QctD QctC QRf Qns Qlz Qmi QgN QcvB Qrv.
Import Qcsn Qcsh QFD QzS QaJ QY Q8T QkH.
Import Lia.
Import Ast HostMemory.
Import QcU QFm Qzm QR7 QF6 QBQ Q9y QEe QVT QvO Q7T QcvD QcvE QET QT QU Qcb Quo Qma QqC Qai Qc0 Qaz QsG Qlj Qau Qa7 Qar QaP Qgl QeC QaW QbT Qkg Qw9 QiG QRU Qt9 QzE Qaf QaD Qnv QZ QaN QQ QbO Qbt Qac QJ Qv8 Qfn Qa4 QN QG Qak Q1Q QjN QeF Qtm Qay QPq Qns Qqx Qlz Qmi QcC Qrv QzZ Qsf QGd Qol QgN Qaw Qah QuX Qm9 QoT QY QOy QMq Qb7 QoC QwN Qk4 QaJ Qbg QaV Qa8 Qbx Qag Qb2 QfD.
Import Qcy QrH.
Import QcqZ QUE QDb Qae Qcs8 Q6d QEB Qan Qcm Qcs3 Qcs6 Qcri QVG Qcrg QDa QAM QcqI Qgs Qd1 Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE QTV Qab Qcsn Qcsh QcvB QcvC Qsb Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdbK QdE6 QdDy.
Open Scope N_scope.
Module LowPrice.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem price_low_words input ctxt s0 k first en site lower bs pl rows n bo arr c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag en ->mapped first ->Yn0 start first bo arr ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n arr+128 ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->Ygp first bo arr pl rows n bs c en ->forall mid p e,evaluate(Qc0.fresh_tx_call,en)=(None,mid) ->caller_path(Yfu "price")Yf1 p(Ydm false)mid ->caller_path YeU Yee e Yf1 p ->Y0I start site e(lower+1) ->forall a,Ydj start a ->w2n a+24<=w2n bs ->memory e a=memory p a.
Proof.
intros D start U P At Mf Output Low Sponge Bo Arr KeyLo Code Sk(_&Inv&Word&Rows)m p e Fresh Head Tail Route.
pose proof Route as(_&_&_&_&_&_&Time&_).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Head));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
destruct(YUe start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yag en(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(Yei2 start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1g start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf c dir floor D U P Mid ltac:(lia)Head Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(key&storage&Sender&Fit&Qsmall&Lsmall&C&Sl&Rt&Order).
pose proof CatEn as(_& (idx&hh&sk0&log0&owner&tab&_&Sk0&J0&_&_&JLo&_) &_).
rewrite Sk in Sk0;injection Sk0 as<-;rewrite J in J0;injection J0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as CodeAt.
pose proof Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")YnT Yag=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)FromPre));exact J).
pose proof(reached_trans _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
intros a Spot Bs.
set(small:=Ynn(YpB bs pl rows n bo arr ts log buf)key).
set(reg:=fun b len=>small b len \/ (b=a/\len=24)).
pose proof(proj1 Spot)as Sp;change(2701132496<=w2n a)in Sp.
pose proof(YjKs p bs pl rows n bo arr ts log buf _ _ Lsmall(Qcsn.YjLB p bs pl rows n bo arr ts log buf a ltac:(lia)Bs(proj1 Lsmall)))as L.
assert(Q:query_owned reg key).
{ split;[exact(proj1 Qsmall)|]. intros v W;destruct(proj2 Qsmall v W)as(b&len&O&In).
exists b,len;exact(conj(or_introl O)In). }
destruct(YjLA input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Ro SiteOut Tail ltac:(lia)BoP Jp ltac:(lia)ltac:(lia)Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender ltac:(intros b len[[(_&O)|(-> &_)]|(-> &_)];[now left|left;lia|now right])ltac:(intro Lo;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(_&WordsE).
exact(WordsE a 24 a(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)Spot ltac:(lia)).
Qed.
End LowPrice.
Import LowPrice.
Module LowSite.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem site_low_words input ctxt s0 k lower first en site bo arr pl rows n bs c rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n c+8<=w2n bs ->w2n bs+80<=w2n bo ->mapped first ->Yn0 start first bo arr ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yag en ->Ygp first bo arr pl rows n bs c en ->reached Yag en YcO site ->YIf start site(lower+1)bs -> (forall mid p e,evaluate(Qc0.fresh_tx_call,en)=(None,mid) ->caller_path(Yfu "price")Yf1 p(Ydm false)mid ->caller_path YeU Yee e Yf1 p ->Y0I start site e(lower+1) ->forall a,Ydj start a ->w2n a+24<=w2n bs ->memory e a=memory p a) ->forall a,Ydj start a ->w2n a+24<=w2n bs ->memory site a=memory en a.
Proof.
intros D start U P Low Bo Mf Seed Rcs At Guard Hit(e&pl0&rows0&n0&bo0&arr0&tx&log&buf&Route&_&_&world&item&_&_&_&_&Layout)Bridge.
pose proof(proj1 Layout)as(h&_&_&Hp&_&_&BsTx&TxH&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yag pre YcO site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjL1 start en pre site M At PreAt Hit PreSite)as<-.
destruct(YwO(Yfu "price")YeU _ _ _ _ _ ToE(ltac:(vm_compute;reflexivity):first_before(Yfu "price")YeU(Ydm false)=Some Yf1))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
pose proof(YjL3 input ctxt s0 k first en mid p lower bs pl rows n bo arr c rcs D U P At Fresh Head ltac:(lia)Mf Seed Rcs Low Bo ltac:(lia)Guard)as Pre.
intros a Spot Bs.
rewrite(Keep h a Hp(proj1 Spot)ltac:(lia)),(Bridge mid p e Fresh Head Tail Route a Spot Bs).
exact(Pre a Spot ltac:(lia)).
Qed.
End LowSite.
Import LowSite.
Module LowCache.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma live_low_clear(start en:S) (bs arr w:word 64)q(a:word 64) (size:N):YdQ start en bs arr ->Yaz en w q ->w2n a+size<=w2n w+40 ->forall c k,YV q c k ->YU a size c k.
Proof.
intros(hp&w1&q1&Hp&_&Wc&_&Gap) (h&Hh&_&_&_&Wq)Place c k Sg.
assert(h=hp)by(unfold Yn in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
assert(E:q1=q/\w1=w).
{ pose proof Wc as(N1& (_&A1) &_&_&R1);pose proof Wq as(N2& (_&A2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite A1 in A2;injection A2 as Addr.
split;[exact(Ya8 en hp hp q1 q(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)|reflexivity]. }
destruct E as(-> & ->).
pose proof Wq as(_&_&_&Tab&Ready).
pose proof(proj1(Ydn en hp q c k Ready Sg))as Lo.
unfold YU;lia.
Qed.
End LowCache.
Import LowCache.
Module LowMessage.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem message_low_word input ctxt s0 k lower site ls ret packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->w2n pl+64<=w2n bs ->reached QG.entry_call start YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->YIf start site(lower+1)bs ->YHc site ->YJh start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->Qsb.Ydj start a ->w2n pl<=w2n a ->w2n a+24<=w2n bs -> (forall(wide:word 64->N->Prop)(watch:word 64->Prop), (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len) ->wide(n2w 88)(w2n bs+80-88) -> (forall p,watch p ->p=a/\(exists b len,wide b len/\YA b len p) /\ ~(w2n log<=w2n p<w2n log+YP) /\ (w2n p+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n p) /\w2n p+8<=w2n msg) -> (sourceBase<=w2n ptr ->YjKU start lower bo arr pl rows n bs c msg tx log buf dir floor fence first wide watch) /\ YjKW start lower bo arr pl rows n bs c msg tx log buf dir floor fence first wide watch/\ YjKX start lower bo arr pl rows n bs c msg tx log buf dir floor fence first wide watch) ->memory ret a=memory site a.
Proof.
intros D start U P Seeds PlBs RootS Enter Body Tr(env0&pl0&rs0&n0&bo0&arr0&tx0&log0&buf0&Via&TsS&JS&Packet)FeeLinks(Layout& (Sender&SenderCell&SenderAl&SenderOwn) & (Cover&Rec&Vs&RawTop&StTop&HeldTop) & (Tables&Cold&Stor&ScanSeed&Warm&SenderReg&Empty&Dest&Safe) & (Links&Inv&Names&BufG) &Slots&Order) (Sp&NibL&_&DigL)Gap Fit Writers.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&_&_&_& (Sponge&Nib&_&Digit) &_).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_).
assert(tx0=tx)by(pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Q&_);change(FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx))in Q;rewrite TsS in Q;now injection Q).
assert(log0=log)by(pose proof(proj1 Names)as Q;change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Q;rewrite JS in Q;now injection Q).
subst tx0 log0.
assert(Owner:YzI site tx log).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BsS&_).
destruct Geo as(G1&G2&G3&G4&G5);exact(proj2(FeeLinks bs tx log BsS TsS JS ltac:(lia)ltac:(lia))). }
set(wide:=fun b len=>owns b len \/low_piece pl b len).
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ apply Cover;left;left;right;right;right;right;right;auto. }
pose proof(YjM0(set_locals ls(dec_clock site))bs tx msg fence first owns pl PlBs Area Tables)as Full.
assert(CoverP:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len H;left;exact(Cover b len H)).
set(watch:=fun p:word 64=>p=a).
assert(Fits:forall p,watch p ->p=a/\(exists b len,wide b len/\YA b len p) /\ ~(w2n log<=w2n p<w2n log+YP) /\ (w2n p+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n p) /\w2n p+8<=w2n msg).
{ unfold watch;intros p ->;split;[reflexivity|split].
- exists(n2w 88:word 64),(w2n bs+80-88);split;[left;exact Area|unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Sp;lia].
- pose proof(proj1 Geo);pose proof(proj1 KeyTx);split;[lia|split;[left;lia|lia]]. }
destruct(Writers wide watch CoverP(or_introl Area)Fits)as(Joint&Create&Sources).
destruct(low_children_from_calls pl input ctxt s0 k lower bo arr pl rows n bs c site ls ret(ValWord packet)key msg ptr tx log buf dir floor fence first wide watch D U P Seeds Digit Nib Sponge ltac:(lia)ltac:(destruct Geo as(_&_&G3&_);lia)Links env0 Via Owner(ex_intro _ pl0(ex_intro _ rs0(ex_intro _ n0(ex_intro _ bo0(ex_intro _ arr0(ex_intro _ buf0 Packet))))))Sender SenderCell SenderAl(or_introl SenderOwn)CoverP Digit Nib Sponge ltac:(lia)CoverP(fun p W=>conj(ltac:(unfold watch in W;subst p;lia):w2n pl<=w2n p) (proj2(Fits p W)))RootS Enter Body Tr Layout(conj Names Geo)Full Cold Stor ScanSeed Warm SenderReg Empty Dest Safe Joint Create Sources)as(Pr&Pl&Cl).
assert(Msite:mapped(set_locals ls(dec_clock site)))by exact(path_mapped _ _ _ _ M0 RootS).
assert(Mem:forall a,watch a ->memory ret a=memory site a).
{ pose proof Layout as(LMsg&LIn&LPtr&LKind&_&_&_&_&LBefore).
destruct(YyV _ ret _(proj1 Msite)Body)as(o&E&PkS&_);injection E as<-.
destruct(Yih7 start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first wide watch M0 RootS Enter Body Tr LMsg LIn LPtr LKind PkS CoverP Full LBefore(fun a W=>ltac:(pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia))Pr Pl Cl(Ycb site(set_locals ls(dec_clock site))eq_refl Links))as(_&_&_&_&Keep).
intros p W;exact(Keep p W ltac:(pose proof(proj2(proj2(proj2(proj2(Fits p W)))));lia)). }
exact(Mem a eq_refl).
Qed.
End LowMessage.
Import LowMessage.
Module LowLoop.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem loop_low_words input ctxt s0 k lower b en caller cut bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->Qsb.Ydj start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n c+8<=w2n bs ->mapped b ->Yn0 start b bo arr ->Yj b bo 32=Word rcs -> (forall pub count,reached QG.entry_call start Yub pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->reached QG.entry_call start Yag en ->Ygp b bo arr pl rows n bs c en ->loop_entry start bo arr pl rows n bs c raw stable rcs en ->YipN start(clock en) -> (exists b0,reached QG.entry_call start YaO b0/\Ya b0(strlit "pl")pl) ->YcM en bs ->Yiu en(Yc0(Yh3 en)) -> (forall sc,reached Yag en YcO sc ->lower+1<=clock sc -> (exists e,YCT start sc e(lower+1)) /\ (YdQ start en bs arr ->YdQ start sc bs arr/\YIf start sc(lower+1)bs) /\ Y2o sc/\YipP start en sc bo arr pl rows n bs c/\YHc sc) -> (forall sc,reached Yag en YcO sc ->lower+1<=clock sc ->Y0H start en sc pl bs) ->reached Yag en Yd0 caller ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->YdQ start caller bs arr -> (forall site ls ret packet env fee key tx log buf dir floor msg ptr fence first rdata rn rcap sdata sn scap,let owns:=YUb bs pl rows n bo arr tx log buf fence first env key(YhX raw rdata rcap stable sdata scap)in reached Yag en YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->3<=rcap ->3<=scap ->YJT start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->YJh start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns(fee_kept env fee) ->YjLS start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first/\ YjLI ret bs arr tx msg(YhX raw rdata rcap stable sdata scap)) ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord c) ->forall a,Qsb.Ydj start a ->w2n pl<=w2n a ->w2n a<=w2n c+16 ->w2n c+40<=w2n bs -> (forall sc,reached Yag en YcO sc ->lower+1<=clock sc ->memory sc a=memory en a) ->memory caller a=memory en a.
Proof.
intros D start U P Seeds LowPl PlBs CodeBo Bo Low Mb Seed Rcs RawEnd StEnd At Guard Entry Hist Payload Link Seed0 Routes Before Msg Run Cut Cache Rest WsEn a Spot Above Upto RoomC Kept.
pose proof LowPl as(Sponge&Nib&_&Digit).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
assert(Tc:lower<=clock caller)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YipQ start en caller lower M At Msg Tc)as(site&ls&ret&val&Hit&Ts&Enter&Body&Tr&Eq).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
assert(Child:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Site|eapply bound_run;exact Enter]).
destruct(YyV _ ret val(YJ _ _(proj1 M)_ _ Child)Body)as(packet& -> &_).
destruct(Routes site Hit Ts)as((e&Admit) &Pack&Reserve&Fee&FeeLinks).
destruct Entry as(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Ready).
destruct(Pack(proj1 Ready))as(_&Packet).
assert(Ten:lower<=clock en)by(pose proof(Yay _ _ _ _ Hit);lia).
destruct(YjLN input ctxt s0 k lower en D U P At Ten Hist)as(env&fee&FeeCell&Names&Credit).
destruct(YST _ _ start en lower ProofBatch0128.QcXY.transaction_output_observer M B U P At Ten)as(bo' &out0&BoEn&Out&_&Under).
pose proof(proj1(proj2 Guard))as Inv.
assert(OutPl:exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yag en)by(destruct Payload as(b0&Rb0&Pl0);exact(YjLc input ctxt s0 k lower en b0 pl D U P Rb0 Pl0 At Ten)).
pose proof Inv as((oh&sk&block&ref&_&_&_&BoArr& (Ob&_) &_) &Cats).
rewrite Ob in BoEn;injection BoEn as<-.
pose proof(proj2(proj2(proj2 Fee)))as FeeWord.
assert(FeeSite:Yj site env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
assert(RawLo:w2n rcs<=w2n raw)by(destruct Seed as(pub&count&txs&rcs' &Pub&Count&_);pose proof(RawEnd pub count Pub Count);lia).
destruct(YjLO input ctxt s0 k lower b en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs D U P LowPl CodeBo Bo Low Mb Seed Rcs RawLo StEnd At Guard RCap SCap Ready Hit ltac:(destruct Packet as(e0& ? & ? & ? & ? & ? & ? & ? & ? &Route&_);exists e0;exact Route)Reserve Fee FeeLinks Enter Body Tr(Names _ _ Hit)FeeSite)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(Rest site ls ret packet env fee key tx log buf dir floor msg ptr fence first rdata rn rcap sdata sn scap Hit Enter Body Tr Eq RCap SCap Ready Facts)as(Writers&CacheR).
pose proof Ready as(_&hp&_&Vat&_).
pose proof(proj1(proj2 Vat))as CatEn.
assert(SiteAt:message_site start site lower msg).
{ split;[exact Site|split;[exact Ts|exists ls;split;[exact Enter|exact(proj1(proj1 Facts))]]]. }
refine(eq_trans _(Kept site Hit Ts)).
rewrite Eq;change(memory ret a=memory site a).
assert(Clear:forall world q,Yaz site world q ->forall c0 k0,YV q c0 k0 ->YU a 24 c0 k0).
{ intros world q LvS.
assert(U1:YC QG.entry_call start(lower+1))by(intros p s f args body loc sh A B0 C E T;exact(U p s f args body loc sh A B0 C E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag s sc fr A T;exact(P tag s sc fr A ltac:(lia))).
pose proof(YjLa input ctxt s0 k(lower+1)en site e bo arr pl rows n bs c D U1 P1 At Hit Admit CatEn(proj1 Ready)Link world q LvS)as Lv.
refine(live_low_clear start en bs arr world q a 24(proj1 Ready)Lv _).
pose proof Lv as(h&_&_&_&_& (Wn&_));rewrite WsEn in Wn;injection Wn as<-;lia. }
pose proof(proj1 Spot)as SpA;change(w2n YG)with 2701132496 in SpA.
refine(message_low_word input ctxt s0 k lower site ls ret packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first _ _ a D U P Seeds PlBs Site Enter Body Tr Packet FeeLinks Facts Spot Above ltac:(lia)_).
pose proof Facts as(_&_&_&_&_&_& (_& (L1&L2&L3&L4&_) &_)).
intros wide watch Cover Area Fits.
refine(YjLT start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first wide watch Writers SiteAt Cover _ _).
- intros p W;destruct(Fits p W)as(-> &Span&Rest0).
exists a,24;split;[|unfold YA;lia].
split;[split;[lia|right;split;[exact Spot|lia]]|].
split;[exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|change(w2n(n2w 88:word 64))with 88;lia]|].
intros world q LvS c0 k0 Sg;exact(Clear world q LvS c0 k0 Sg).
- intros p W;destruct(Fits p W)as(-> &Span&Rest0).
split;[exact Span|split;[unfold YjLQ;split;[left;exact Above|split;[left;lia|destruct Rest0 as(Nj&Kb&_);split;[exact Nj|split;[exact Kb|lia]]]]|]].
intros world q LvS c0 k0 Sg;pose proof(Clear world q LvS c0 k0 Sg)as Q;unfold YU in*;lia.
Qed.
End LowLoop.
Import LowLoop.
Module LowPayment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ydj:=Qsb.Ydj.
Definition payment_low_words(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,YkX start bo pl bs cell ->forall first rcs,reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs cell ->Yn0 start first bo arr ->Yj first bo 32=Word rcs ->Yhn2 first bs pl rows n bo arr cell ->YjIL start first bo ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path YnH YcO site Yag en ->reached Yag en YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yag en Yd0 caller ->evaluate(Yd0,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yd0 caller Yba u ->evaluate(Yba,u)=(None,mark) ->lower<=clock mark -> (exists cut,evaluate(Yb3,caller)=(None,cut) /\Yl cut=Yl u/\clock cut=clock u) ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell) ->w2n cell+40<=w2n bs ->forall a,Ydj start a ->w2n pl<=w2n a ->w2n a<=w2n cell+16 ->memory caller a=memory en a.
Theorem payment_low_from_loop input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->Yg8 start lower ->Yfx start(lower+1) ->Y9m start lower ->payment_low_words start lower.
Proof.
intros D start lower U P Seeds Prior Returns Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix WsEn RoomC a Spot Above Upto.
destruct(Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Scan&Loop).
destruct(YjIM start first bs pl rows n bo arr cell rcs Vectors Ntx Cell)as(raw&stable&Raw&St&RawEnd&StEnd).
destruct(Loop raw stable Raw St)as(V&Writes).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
pose proof(evaluate_clock _ _ _ _ Body)as Tbody.
change(clock mid<=clock site-1)in Tbody.
destruct(payment_history input ctxt s0 k low site first en bo arr pl rows n bs cell D U P Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia)Rb Cat Root ltac:(lia)State)as(Hist&Guard).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YUj input ctxt s0 k low first en bo arr pl rows n bs cell D U P Seeds Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yag en YcO sc ->lower+1<=clock sc ->forall a,Ydj start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D U P Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(lia)Order ltac:(lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D U P CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
assert(BeforeAll:forall sc,reached Yag en YcO sc ->lower+1<=clock sc ->Y0H start en sc pl bs).
{ intros sc At Ts b1 key1 p1 _ _ _ Sp1 _ Up1;exact(KeptAll sc At Ts p1 Sp1 Up1). }
destruct Prefix as(cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(YjLF input ctxt s0 k lower en caller cut u bs pl rows n bo arr D M(Yab _ _ _ D)Root Visit Reach U P Run ltac:(lia)Frame Scan)as Paid.
pose proof(YjM7 start en caller u bs pl rows n bo arr cell M(Yab _ _ _ D)Root State Sel Paid)as Cache.
exact(loop_low_words input ctxt s0 k lower first en caller cut bo arr pl rows n bs cell raw stable rcs D U P Seeds PlSpot PlBs KeyBound Order CellEnd(path_mapped _ _ _ _ M Rb)Seed Cell RawEnd StEnd Root Guard V Hist(ex_intro _ b0(conj R0 Pl0))Link Reads Sites BeforeAll Visit Run ltac:(lia)Cache Writes WsEn a Spot Above Upto RoomC(fun sc At Ts=>KeptAll sc At Ts a Spot ltac:(lia))).
Qed.
End LowPayment.
Import LowPayment.
Module LowMerge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition merge_low_words(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,YHz start bo arr pl rows n bs cell ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path YnH YcO site Yag en ->reached Yag en YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yag en Yd0 caller ->evaluate(Yd0,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yd0 caller Yba u ->evaluate(Yba,u)=(None,mark) ->lower<=clock mark -> (exists cut,evaluate(Yb3,caller)=(None,cut) /\Yl cut=Yl u/\clock cut=clock u) ->low_kept start cell en mark.
Theorem low_words_from_merge(start:S)lower:mapped start ->merge_low_words start lower ->transaction_low_words start lower.
Proof.
intros M Steps bo arr pl rows n bs cell en fin rv Places R Tx Cut C a Spot Upto.
pose proof(proj1 Places)as(b&_&_&_&_&_&_&_&Key&Bound).
destruct(Yg9 _ _ _ _ ProofBatch0139.QVF.receipt_invoke_path _ _ _ _ _(reached_root Yag en)Tx)as(site&exit0&Trail&Seen&_&Return).
destruct(Ykm _ _ _ _ _ Trail _ _ Return)as(final&E&Eq).
rewrite Tx in E;injection E as<-.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Seen Return)as(vs&pc&ls&rt&val&mid&z&Args&Look&Before&Body&After&End&Frame&_).
assert(Tz:lower<=clock z)by(pose proof(Ya7 _ _ _ _ _ _ _ _ After Tx End);lia).
pose proof(evaluate_clock _ _ _ _ End)as Tmid.
change(clock z<=clock mid)in Tmid.
pose proof(evaluate_clock _ _ _ _ Body)as Tsite;change(clock mid<=clock site-1)in Tsite.
assert(Tick:clock site<>0).
{ intro Zero;unfold YcO in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return.
rewrite Args,Look,Zero in Return;discriminate Return. }
pose proof Look as L;unfold lookup_code in L.
rewrite(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R Seen)),ProofBatch0139.QVF.wrapper_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
assert(Enter:QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One)by(exists vs;exact(conj Args(conj Look Tick))).
set(caller:=set_var(strlit "out")val(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R After))as Mc.
assert(Mz:mapped z)by exact(YI _ _ _ _ End Mc).
refine(eq_trans(f_equal(fun u:S=>memory u a)(eq_trans Eq Frame))_);cbn beta;change(memory z a=memory en a).
pose proof End as Full;rewrite message_settlement_site in Full.
destruct(Yg9 _ _ _ _ YatO _ _ _ _ _(reached_root _ caller)Full)as(u&last&Way&At&_&Suffix).
destruct(Ykm _ _ _ _ _ Way _ _ Suffix)as(done&E2&F2);rewrite Full in E2;injection E2 as<-.
destruct(YaE merge_call YDc u last rv eq_refl Suffix)as(mark&Call&Tail).
assert(Here:reached Yd0 caller Yba u)by(rewrite message_settlement_site;eapply reached_child;[exact At|apply seq_left_run]).
change(evaluate(Yba,u)=(None,mark))in Call.
pose proof(YaP _ _ _ _ Here)as Exit;rewrite End,Call in Exit;cbn[snd]in Exit.
pose proof(YI _ _ _ _ Call(path_mapped _ _ _ _ Mc Here))as Mm.
refine(eq_trans(f_equal(fun u:S=>memory u a)F2)_);cbn beta;change(memory last a=memory en a).
refine(eq_trans(Yehl mark last _(Yi6 a(memory mark a))(proj1 Mm)Tail eq_refl)_).
enough(Step:low_kept start cell en mark)by exact(Step a Spot Upto).
refine(Steps bo arr pl rows n bs cell en fin rv Places R Tx Cut C site ls mid val caller z Trail Seen Enter Body ltac:(lia)eq_refl After End Tz u mark Here Call ltac:(lia)_).
destruct(YAr _ _ _ _ _ Way)as(cut&Prefix&Same).
destruct(YAq _ _ _ _ _ Way)as(other&Other&Time).
rewrite Prefix in Other;injection Other as<-.
exists cut;exact(conj Prefix(conj Same Time)).
Qed.
End LowMerge.
Import LowMerge.
Module LowTransaction.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transaction_low_from_payment input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YjIN start lower ->payment_low_words start lower -> (forall b cell bs en,reached QG.entry_call start Yag en ->lower<=clock en ->reached QG.entry_call start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n cell+128<=w2n bs/\Yk3i start(w2n cell+40)) -> (forall b pl en,reached QG.entry_call start Yag en ->lower<=clock en ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Yk3d start pl) ->transaction_low_words start lower.
Proof.
intros D start U P Work Paid Room PayAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(low_words_from_merge start lower M _).
intros bo arr pl rows n bs cell en fin rv(Places&first&Rb&Cat)Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(YMh input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Scan&Count&After&Init&Layout).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as((PlSpot&WsEn) &KeyBound&Sk).
pose proof Places as(_&_&_&_&_&_&_&_&_&Order).
pose proof State as(((((_&_&PlBs&_) & (idx&hh&key&j&bs0&tab&_&_&_&_&_&_&_&Gap& (Bo&_) &_) &_) &_) &_) &_).
pose proof(low_spot_up start pl bo PlSpot ltac:(lia))as BoSpot.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Above:forall hp,Yn site hp ->w2n arr<=w2n hp).
{ destruct(YjA3 start en bo arr pl rows n bs cell M(Yab _ _ _ D)Root State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private& (_&_&_& (top&Pt&_&Max&_) &_) &_).
destruct State as((((_&_& (h&l&buf' &items&index&H&_&_&_&Low&High&_) &_) &_) &_) &_).
unfold Yn in H,Pt;rewrite Pt in H;injection H as<-.
exact(Yj9z en site arr top C Seen Pt ltac:(lia)Max). }
pose proof(eq_trans(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnT Yag=true)Visit))Bo)as Bc.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Entry]).
destruct(YyV _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(out& -> &Ptr&_).
destruct Prefix as(cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(YjIA input ctxt s0 k lower caller cut D M(Yab _ _ _ D)Cont U P Run ltac:(lia)en bs pl rows n bo arr cell u Root State Sel Scan)as Steps.
assert(Exits:YjGg start caller lower bs pl rows n bo arr).
{ intros body K x y ret R E T. pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjGq input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E T(YjGt start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R(Steps body K x R))).
intros ->;exact(YjIJ start caller x(proj1 M)Cont R). }
assert(Leaves:forall tx outer src,YjHi caller tx outer src).
{ intros tx0 outer src body K x y ret R E.
pose proof(YaP _ _ _ _ R)as Cost;rewrite Run,E in Cost;cbn[snd]in Cost.
pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjHY input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E ltac:(lia) (YjGt start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R(Steps body K x R))tx0 outer src).
intros ->;exact(YjIJ start caller x(proj1 M)Cont R). }
assert(Scratch:Yb5 caller Yc2 Yc1 YG).
{ rewrite Name;exact(proj2(YdTv start _ mid out M(Yab _ _ _ D)Msg Body)). }
pose proof(proj1 PlSpot)as Front.
destruct(YjI9 start en caller u bo arr pl rows n bs cell M(Yab _ _ _ D)Root State(reached_trans _ _ _ _ _ _ Visit Reach)Order KeyBound Reach ltac:(lia)Scratch(path_mapped _ _ _ _ M Cont)cut Run Frame Leaves(YjHM input ctxt s0 k lower caller cut D M(Yab _ _ _ D)Cont U P Run ltac:(lia)u Frame bs pl rows n bo arr)Sel Scan)as(Sites&Link).
pose proof(Paid bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid _ caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark(ex_intro _ cut(conj Run(conj Frame Clock)))WsEn)as Low.
pose proof(YjGh start caller cut lower bs pl rows n bo arr(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Visit))Run ltac:(lia)Exits)as Accounts.
subst caller.
pose proof(YjGd start first site mid cut u ls out lower bo arr pl rows n bs rcs M(Yab _ _ _ D)U P RSite Entry Body Time(reached_trans _ _ _ _ _ _ Root Visit)Run Frame Bc BoSpot Order(Above out Ptr)Seed Cell Init Layout Accounts)as Keep.
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
set(caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)mid))in*.
pose proof State as(((CatS&CacheS&_) &_) &_).
assert(BeforeU:YdQ start u bs arr).
{ destruct(YJL start u(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init0&To).
exact(YjIE start en o u u bs pl rows n bo arr M Root Route(ex_intro _ cell CatS)CacheS(YjI6 start en o u u bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init0 Route Sel Sites)). }
assert(RoomC:w2n cell+128<=w2n bs).
{ pose proof Places as(b1&Rb1&_&Wb1&Bb1&_).
destruct(Room b1 cell bs en Root ltac:(lia)Rb1 Wb1 Bb1)as(Q&_);exact Q. }
intros a(Spot&Origin)Upto.
assert(AboveA:w2n pl<=w2n a).
{ pose proof Places as(b1&Rb1&Pl1&_).
exact(Origin pl(PayAt b1 pl en Root ltac:(lia)Rb1 Pl1)). }
refine(eq_trans _(Low ltac:(lia)a Spot AboveA Upto)).
refine(eq_trans _(Keep a Spot(or_introl _)));[|lia].
refine(QdE6.TopOutSites.top_out_scan_low(w2n cell+40)input ctxt s0 k en u mark bs pl rows n bo arr lower D M(Yab _ _ _ D)U P Root Route Inc Tmark(proj1(proj2 PlSpot))Front PlBs _ KeyBound Order ltac:(lia) (ex_intro _ cell CatS)_ ltac:(lia)_ BeforeU a(proj1 Spot) (proj1(proj2 Spot))ltac:(lia)).
- pose proof Places as(_&_&_&_&_&_&_&_&K0&_);exact K0.
- intros o Init0 To world Key Workspaces b final Build FrameB RunB hp item Ptr0 WC SeedB.
exact(YjI6 start en o u b bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init0 Route Sel(YjI5 en u b bs pl rows n bo arr FrameB Sites)).
- intros w Ww;rewrite WsEn in Ww;injection Ww as<-;lia.
Qed.
End LowTransaction.
Import LowTransaction.
Import QeF Qai5 Qay Qk4 Qbs QaC QaI QaW Qai.
Import QN QT QJ Qaf QaN Qag Qc4 QbT Qbt Qd1 QU ProtectedGlobal Qbx.
Import Qa8 Qbg QG Qaz Qak QQ QY QaV Qdk Qgj QaX Qa4 Qae Qac Qah QaT Qaw QZ Qan QeS QgU QaJ QaD Qiy Qid QeA QbX Qiu Qb7 Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq QaE QbM Qa7 Qar QbJ Qo4 Qr3 QAn QcQ Qfp Qfx Qao.
Import QjN Qet QbY Qdc QaP QavT Qcb Qat Qfn QtL Qazl Qazm.
Import SiteTracker Qanb.
Import QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRL QaRN QaRg QaRl QaYL Qabx.
Import QeC Qva Qcm Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QQm Qcb QaE QeF Qar Qcy QcC.
Import Qag.
Import QaT.
Import Qr3 QAn.
Import QbJ QaX.
Import Qc0 QcQ Qo4 QjH QaJ QN1 QZY Qb0z Qaw Qat QjN QZ Qan QaN Qfx Qaf Qfp Qau Qay QU QaW Qbs QhK QcYT QcYU QaC QT Qah QQ QaI Qac Qai QJ Qab QY QN QG Qae.
Import pan_commonProps.
Import Qfn QYQ QcoY QN1 Qdr QkZ Qk4 Qdz QbM.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Qcv Q8b Qtf Qcy QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 QaC Q8L Qb7 Qat Qcb QeF Qpe Q0K QlO QhE Qjw QcU Qj1 QjK QcF Qfp QbT Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl QMX Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qlz Qpn QoM QiH Qjg QcZK QrH QcC Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QaE Qay Qbx QcQ.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qa4 Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 Qgl QSX Qak Qvv QyQ QaR QfC Qa3.
Import QeC.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qan Qcm Qah Qaw Qke QBE Qsu Qag Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qaf QIH QaV QJd QG QdT Qb2 Qbg QaI QT QU Qaz Qao QN QQ QZ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai QaW Qet QRx QvN.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import QbT Qbt Qai Qof QUp Qhi Qhl Qj0 Qdk QBb Qah Qaw Qfp QTO Qf1 QbJ Qo4 QqB Qha Qa7 Qar Qeg.
Import QcZN Qan Qbsb.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qay Qji QaT Qj6 Qdu QpX QRT QyY QaE Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ QZ Qfx QaI QJ Qaf Qa5 QaR Qab QaD Qaz Qak QU QaC.
Import Qao FrameIterationWork.
Import QY Qer Qag Qcw Qkc QcF Qbs Qae QaW Q7S Q2i QQ3 QcK Q6K Qac.
Import Q90 QbRF Q8d Q91.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import QbT Qc4 QKw Qhl Qgs Qb7 QaJ Qd1 Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qc0 Qfq Qay Qfn QKk QcQ Qbg QEz Qdr QDu QFV QjH QK5 QaN Qdk Qgj Qa4 QeS QgU Qiy Qid QeA QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO QbM Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr QeC Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qdc Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC Qvb QIm QOf QCz QHq Qkq.
Import Qkz.
Import Qcm Qan QvH QDr Qbt QLG Qbx QaE QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QaC Qcv QeB Qa8 QEc Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 QaD Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV QaV.
Import Qeg.
Import Qaw.
Import Q73 Qae QaW QbRb Qac Qah Qag QU.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qaz Qab Qer QaX QT Qom Qaf QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import QZ Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG QkH.
Import Qag Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qaf Qoj Qak Qaz QqA Qht QaJ Qay QaE QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY Qjv QnS QkI QZ Qab Qac QgA QfJ QmF Qae Qan QgG Qa3 QpW Qbr QaR Qkn Qbg Qa8 QaD QaV Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qnv Qss Qg1 Qsd Qht QoW Qmo QSD.
Import QchF.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import QaC FrameIterationWork Qa5 QaR QrV QiH Qqg Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QMX QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QjK QcF Q6D Qgs Q8A.
Import QRf QIW Qc3f QH3 Qpl QtM QcHx QoT QXx Qay QcI0 QcI4 Qk4 Q7H Q2M Qc3e QkH QiG Qzm Q6c QUK Qcpa Qcpb.
Import QbT QfA QZs QCx QL7 QWR Qeg QjH QcQ QZt QY0 QUW QaN Qc4 Qbt Qd1 ProtectedGlobal Qgj QaX Qa4 QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qag Qbx QaV Qah Qaw Qan QaD.
Import QYx QY3 Qvb.
Import QZk.
Import QOS QZu QZJ Qcb QUI Qvt Qak QU Qac QQ QN QT Qaf QJ QaJ QaW QeS Qev Qdr Qab Qaz Qdk Qdz Qlj QaP QEx Qau Qar Qiq QaE QZ Qb7 Qat QG QY Qpb Qae Qai QaT Qa8 QbM QDo Quo Qbg QtL QPI QXl Qcy Qlz Qcv QZD QU1 QgN QQE QE3 QWL Q1r Q1N QzZ QsG Q1T QeF QcC Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QfD QKZ Qcph QXm QPS QcqA Qtm Qrv Q9h Q63 Q9R Qh6 QSE QRO QwN QeO QdT QHv QoC Qc0 QbX QqP Qma QeA QTp.
Import QQ1 QcqF QaE QwK QiG QcqB QcqC.
Import Qc0 QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QGd Q63 QcvL QdDg QdDh QdDi QdDs.
Import Qcpo Qsf QciA QcvA Q2M QfD Qcph QPS QcqA QcqX.
Import Qcb QcvM QKZ QgN QZ QU Qa7 QaT Qau Qae QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA QbT Qar Qan ProtectedGlobal Qag.
Import Qc3d Qc3Q.
Import SiteTracker Q9R Qrv QXm QqP.
Import QUF QSV QzZ Qtm QTp Qk4 QdDx QdDc QTV Qab Qcsn Qcsh QcvB QcvC Qsb Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdbK QdE6 QdDy.
Module LowTransactionHold.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma transaction_after_beacon(start b en:S)lower:mapped start ->reached root start YaO b ->reached root start Yag en ->lower<=clock en ->beacon_entered b lower.
Proof.
intros M Rb0 Ren Time.
destruct(YIB start en M Ren)as(init0&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Ti.
destruct(YK9 start init0 M Seen)as(b1&At&Path).
pose proof(Yfl start b b1(proj1 M)Rb0 At)as<-.
pose proof(path_mapped _ _ _ _ M At)as Mb.
pose proof(Yts _ _ _ _ _ b init0 systems_loop_route(proj1 system_effects_checked) (proj1 Mb)Path)as Way.
change(caller_path Ylu(Seq Yen YfA)init0(Seq YjN Yoh)b)in Way.
destruct(Ywy Ylu _ init0 b YjN Yoh eq_refl Way)as(ret&Run&Next).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Next))as Tr.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&_&Eq).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(rewrite Eq in Tr;change(clock init0<=clock mid)in Tr;lia).
pose proof(evaluate_clock _ _ _ _ Body)as Tick.
exists(set_locals ls(dec_clock b));split;[|exact(N.le_trans _ _ _ Tm Tick)].
assert(Rc:reached YaO b YjN b)by(change YaO with(Seq YjN Yoh);eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite(proj2 beacon_call_shape)in Rc;eapply reached_child;[exact Rc|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look(Ykw _ _ _ _ Run))).
Qed.
  Theorem transaction_low_words_hold input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC root start lower ->YB root start lower ->YbO start lower ->Yg8 start lower ->Yfx start(lower+1) ->Y9m start lower ->transaction_low_words start lower.
Proof.
intros D start lower U P Seeds Prior Returns Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(transaction_low_from_payment input ctxt s0 k lower D U P(YjMT input ctxt s0 k low D U P Seeds Prior Returns Work) (payment_low_from_loop input ctxt s0 k low D U P Seeds Prior Returns Work)_ _).
- intros b cell bs en Ren Ten Rb Ws Bs.
destruct(transaction_after_beacon start b en lower M Rb Ren Ten)as(sys&Rs&Time).
destruct(Yk3k input ctxt s0 k b sys lower D U P Rb Rs Time)as(w&bs1&lo&hi&Ws1&Bs1&Room&_).
rewrite Ws in Ws1;injection Ws1 as<-;rewrite Bs in Bs1;injection Bs1 as<-.
split;[exact Room|].
intros b1 w1 Rb1 Ww;pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
rewrite Ws in Ww;injection Ww as<-;lia.
- intros b pl en Ren Ten Rb Pl.
destruct(transaction_after_beacon start b en lower M Rb Ren Ten)as(sys&Rs&Time).
destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b lower pl D U P Rb ltac:(pose proof(Yay _ _ _ _ Rs);lia)Pl)as(ws&_&_&Org);exact Org.
Qed.
End LowTransactionHold.
End Qdcl.
Module Qdcm.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qdc.
Definition YlLP(gas:word 64):=N.min 16777216(w2n gas).
Definition YlLQ(limit:N)(a b gas:word 64):=w2n a+YlLP gas<=limit/\ w2n b+w2n gas<=limit.
Definition charge(gas left bank sg floor:word 64):=YTc false(gas-left-bank-sg)%w floor.
Definition allowance(limit:N)(a b:word 64):=2*limit-(w2n a+w2n b).
  Lemma YlLR limit(a b gas left bank sg floor intrinsic regular:word 64)spill:limit<=200000000 ->YlLQ limit a b gas ->w2n intrinsic<=w2n gas ->w2n regular<=w2n intrinsic ->w2n regular<=16777216 ->w2n floor<=YlLP gas ->let launch:=w2n(YadO gas intrinsic regular)in let reserve:=w2n(YadP gas intrinsic regular)in w2n bank<=reserve+w2n intrinsic ->w2n left+w2n bank<=w2n gas ->w2n left+spill<=launch+w2n regular ->w2n sg=reserve+(w2n intrinsic-w2n regular)+spill-w2n bank ->let u:=launch-w2n left in let a':=(a+charge gas left bank sg floor)%w in let b':=(b+sg)%w in u<=16777216/\w2n a'<=limit/\w2n b'<=limit/\ allowance limit a' b'+u<=allowance limit a b.
Proof.
intros Low(A&B)Paid Part Cap Floor launch reserve Bank Left Rem State u x y.
destruct(YadQ _ _ _ Paid Cap)as(L&G);fold launch reserve in L,G.
unfold YlLP in A,Floor.
assert(Used:w2n(gas-left-bank)%w=w2n gas-w2n left-w2n bank).
{ rewrite !word_sub_w2n by(apply WORD_LS;try rewrite word_sub_w2n by(apply WORD_LS;lia);lia);lia. }
assert(Net:w2n sg<=w2n(gas-left-bank)%w)by(clear - Rem Left Used G State Part;lia).
assert(C:w2n(charge gas left bank sg floor)=N.max(w2n(gas-left-bank)%w-w2n sg)(w2n floor)).
{ unfold charge;rewrite YadF,word_sub_w2n by(apply WORD_LS;lia);reflexivity. }
assert(Max:w2n(charge gas left bank sg floor)<=N.min 16777216(w2n gas))by(clear - L G State Part C Used Floor Cap;lia).
assert(Regular:w2n a+w2n(charge gas left bank sg floor)<=limit)by(clear - A Max;lia).
assert(Storage:w2n b+w2n sg<=limit)by(clear - B Used Net;lia).
assert(Charge:u<=w2n(charge gas left bank sg floor)+w2n sg).
{ unfold u;clear - C Used G Bank;lia. }
assert(Small:u<=16777216)by(unfold u;clear - L;lia).
clear - Low Regular Storage Small Charge.
unfold allowance,x,y;rewrite !QsF.sum_value by(unfold QsF.wrap;lia);lia.
Qed.
End Qdcm.
Module Qdcn.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT Qa6 Qa3D Qa3E.
Open Scope N_scope.
Definition YlLS(w:word 64):word 64:=if word_lt w(n2w 0)then n2w 0 else w.
Lemma YlLT(w bank:word 64)n:w2n bank<=200000000 ->n<=200000000 ->(w+bank)%w=n2w n ->w2n(YlLS w)=n-w2n bank.
Proof.
intros B Cap Sum.
assert(L:word_lt w(n2w 0)=(2^63<=?w2n w)).
{ pose proof(WORD_LT w(n2w 0))as L;rewrite !word_msb_w2n in L;change(INT_MIN 64)with(2^63)in L;change(w2n(n2w 0:word 64))with 0 in L;change(2^63<=?0)with false in L.
destruct(2^63<=?w2n w),(word_lt w(n2w 0));try reflexivity;exfalso.
- assert(X:false=true)by(apply(proj2 L);right;split;[reflexivity|intro H;discriminate H]);discriminate X.
- destruct(proj1 L eq_refl)as[(_&H)|(H&_)];[lia|discriminate H]. }
unfold YlLS;rewrite L.
pose proof(QsF.YhvL w bank)as Cases.
rewrite Sum,w2n_n2w,!N.mod_small in Cases by(change(dimword 64)with 18446744073709551616;lia).
unfold QsF.wrap in Cases;clear Sum;pose proof(w2n_lt w)as Lt;change(dimword 64)with 18446744073709551616 in Lt.
change(2^63)with 9223372036854775808.
destruct(N.leb_spec 9223372036854775808(w2n w));[change(w2n(n2w 0:word 64))with 0|];lia.
Qed.
End Qdcn.
Module Qdco.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qam Qa6 Qa3D Qa3E QaM QZ Qaj.
Open Scope N_scope.
Import Qdb QJ QaN.
  Theorem YlLU {F} (s t:state 64 F)bo before state_gas floor tail ret:code s=Yi ->FLOOKUP(globals s) (strlit "bo")=Some(ValWord bo) ->Ya s(strlit "used_before_refund")before ->Ya s(strlit "tx_state_gas_nat")state_gas ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->evaluate(YadJ tail,s)=(Some(panSem.Return ret),t) ->exists(v last:state 64 F)a b,Yj s bo 0=panSem.Word a/\Yj s bo 8=panSem.Word b/\ reached(YadJ tail)s tail v/\ evaluate(tail,v)=(Some(panSem.Return ret),last) /\ FLOOKUP(globals v)(strlit "bo")=Some(ValWord bo) /\ Yj v bo 0=panSem.Word(a+YTc false(before-state_gas)%w floor)%w/\ Yj v bo 8=panSem.Word(b+state_gas)%w.
Proof.
intros C Bo Before State Floor E.
destruct(Yzo _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(args&p&ls&sh&val&z&last&A&L&_&Max&At&Body).
rewrite C in L.
assert(V:val=ValWord(YTc false(before-state_gas)%w floor)).
{ assert(Sub:eval s(Op Sub[Var Local(strlit "used_before_refund");Var Local(strlit "tx_state_gas_nat")])=Some(ValWord(before-state_gas)%w))by(cbn[eval extra.OPT_MMAP];rewrite Before,State;reflexivity).
pose proof A as H;unfold YadI in H;cbn[extra.OPT_MMAP]in H;rewrite Sub,Floor in H;injection H as<-.
exact(YadE false _ _ _ _ _(dec_clock s)_ _ L Max). }
subst val;set(charged:=YTc false(before-state_gas)%w floor)in*.
pose proof(YadM _ _ _ _ L(set_locals ls(dec_clock s))_ _ C Max)as Inv;unfold Yx in Inv;injection Inv as M G.
lazymatch type of Body with evaluate(_,?start)=_=>set(entry:=start)in*end.
assert(Bo':FLOOKUP(globals entry)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z) (strlit "bo")=Some(ValWord bo));rewrite G;exact Bo).
assert(Ch:Ya entry(strlit "tx_regular_gas")charged)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sg:Ya entry(strlit "tx_state_gas_nat")state_gas)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact State).
destruct(YcY _ _ _ _ _ _ Body)as(u&First&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(v&Second&End).
destruct(YadL _ _ _ _ _ _ Bo' Ch First)as(a&Old&NewCell&Other).
destruct(Ybl _ _ _ _ First)as(Loc&Gl).
assert(Bu:FLOOKUP(globals u) (strlit "bo")=Some(ValWord bo))by(rewrite Gl;exact Bo').
assert(Su:Ya u(strlit "tx_state_gas_nat")state_gas)by(unfold Ya;rewrite Loc;exact Sg).
destruct(YadL _ _ _ _ _ _ Bu Su Second)as(b&Old' &NewCell' &Other').
assert(D:(bo+n2w 0)%w<>(bo+n2w 8)%w)by(intro X;apply(proj1(Ydy bo 0 8 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in X;discriminate).
exists v,last,a,b.
split;[unfold Yj;rewrite<-M;exact Old|].
split;[unfold Yj;rewrite<-M;unfold Yj in Old';rewrite Other in Old' by congruence;exact Old'|].
split.
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
split;[exact End|].
split;[rewrite(proj2(Ybl _ _ _ _ Second));exact Bu|].
split;[unfold Yj;rewrite Other' by exact D;exact NewCell|exact NewCell'].
Qed.
End Qdco.
Module Qdcp.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qdb QJ QaN Qdc Qdcm Qdcn Qdco.
Definition counters {F} (s:state 64 F)bo a b:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\ Yj s bo 0=panSem.Word a/\Yj s bo 8=panSem.Word b.
Definition YlLV(gas left bank intrinsic regular sg:word 64):=let launch:=w2n(YadO gas intrinsic regular)in let reserve:=w2n(YadP gas intrinsic regular)in w2n bank<=reserve+w2n intrinsic/\ w2n left+w2n bank<=w2n gas/\ exists spill(raw:word 64),w2n left+spill<=launch+w2n regular/\ (raw+bank)%w=n2w(reserve+(w2n intrinsic-w2n regular)+spill) /\ sg=YlLS raw.
Lemma YlLW {F} limit(s t:state 64 F)bo a b gas left bank sg floor intrinsic regular ret:limit<=200000000 ->YlLQ limit a b gas ->w2n intrinsic<=w2n gas ->w2n regular<=w2n intrinsic ->w2n regular<=16777216 ->w2n floor<=YlLP gas ->YlLV gas left bank intrinsic regular sg ->code s=Yi ->counters s bo a b ->Ya s(strlit "used_before_refund") (gas-left-bank)%w ->Ya s(strlit "tx_state_gas_nat")sg ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->evaluate(YadJ charge_tail,s)=(Some(panSem.Return ret),t) ->let u:=w2n(YadO gas intrinsic regular)-w2n left in exists v last a' b',reached(YadJ charge_tail)s charge_tail v/\ evaluate(charge_tail,v)=(Some(panSem.Return ret),last) /\counters v bo a' b' /\ u<=16777216/\ w2n a'<=limit/\w2n b'<=limit/\ allowance limit a' b'+u<=allowance limit a b.
Proof.
intros Low Room Paid Part Cap Floor(Bank&Left&spill&raw&Rem&Eq& ->)C(Bo&A&B)Gross State Fl E u.
destruct(YlLU _ _ _ _ _ _ _ _ C Bo Gross State Fl E)as(v&last&x&y&X&Y&R&End&Bv&Xv&Yv).
rewrite A in X;rewrite B in Y;injection X as<-;injection Y as<-.
exists v,last;do 2 eexists;split;[exact R|split;[exact End|split;[exact(conj Bv(conj Xv Yv))|]]].
refine(YlLR _ _ _ _ _ _ _ _ _ _ spill Low Room Paid Part Cap Floor Bank Left Rem _).
apply YlLT;[| |exact Eq];destruct Room as(_&G);pose proof(proj2(YadQ _ _ _ Paid Cap));lia.
Qed.
End Qdcp.
Module Qdcq.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qdb QJ QaN Qdc Qdcm QXh Qak QbX QG Qdcp QU.
Local Opaque evaluate Yi.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition YlLX(s:state 64 F):=reached QG.entry_call start Yen s.
Definition residual(s:state 64 F)left:=forall bo a b,counters s bo a b ->allowance limit a b<=left.
Definition charge_site s t entry pay:=YlLX s/\ reached QG.entry_call start YdM(dec_clock s) /\ evaluate(YdM,dec_clock s)=(None,t) /\ reached YdM(dec_clock s)Yag entry/\reached Yag entry(YadJ charge_tail)pay.
Definition charge_inputs:=forall s t entry pay settled out gas left bank sg floor,charge_site s t entry pay ->reached Yag entry Yand settled ->Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->Yj settled out 0=panSem.Word left ->Yj settled out 56=panSem.Word bank ->Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->Ya pay(strlit "tx_state_gas_nat")sg ->eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->exists bo a b intrinsic regular,counters pay bo a b/\YlLQ limit a b gas/\ w2n intrinsic<=w2n gas/\w2n regular<=w2n intrinsic/\w2n regular<=16777216/\ w2n floor<=YlLP gas/\YlLV gas left bank intrinsic regular sg/\ debit(dec_clock s) (w2n(YadO gas intrinsic regular)-w2n left).
End Rows.
End Qdcq.
Module Qdcr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qdb QJ QaN QXh Qak Qdc Qdcn.
Definition YlLY:prog 64:=If(Cmp Less(loc "tx_state_gas")(panLang.Const(n2w 0))) (Assign Local(strlit "tx_state_gas_nat")(panLang.Const(n2w 0)))panLang.Skip.
Definition YlLZ:exp 64:=Op Add[RField 1(loc "intrinsic");Yana 72].
Definition YlLa:=Dec(strlit "tx_state_gas")One YlLZ(Dec(strlit "tx_state_gas_nat")One(loc "tx_state_gas")(Seq YlLY(YadJ charge_tail))).
Lemma YlLb:prefix_target(YaeT "tx_state_gas") [strlit "used_before_refund";strlit "out";strlit "intrinsic"]Yanc=Some YlLa.
Proof. reflexivity. Qed.
Lemma YlLc {F} (s t:state 64 F)w:Ya s(strlit "tx_state_gas")w ->Ya s(strlit "tx_state_gas_nat")w ->evaluate(YlLY,s)=(None,t) ->Ya t(strlit "tx_state_gas_nat")(YlLS w) /\memory t=memory s/\ forall k,k<>strlit "tx_state_gas_nat" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros R S E;destruct(QiQ.YdGm _ _ _ _ _ E)as(v&G&Eq).
unfold loc in G;cbn[eval]in G;unfold Ya in R;rewrite R in G.
change(Some(ValWord(if word_lt w(n2w 0)then n2w 1 else n2w 0:word 64))=Some(ValWord v))in G.
injection G as<-;unfold YlLS.
destruct Eq as[(Z& ->)|(NZ&x&X& ->)].
- destruct(word_lt w(n2w 0));[discriminate Z|auto].
- destruct(word_lt w(n2w 0));[|congruence];injection X as<-.
unfold Ya;cbn[set_var set_locals memory locals];rewrite FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|intros k K;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]].
Qed.
End Qdcr.
Module Qdcs.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qa6 QeQ Qa1 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qdb QJ QaN QXh Qak Qdc QaD Qdcn.
Import Qdcr Qgv.
Theorem YlLd {F} (s t:state 64 F)ret:evaluate(Yag,s)=(Some(panSem.Return ret),t) ->exists(settled charge last:state 64 F)out gas left bank state_fee delta,reached Yag s Yand settled/\ Ya settled(strlit "gas")gas/\ Ya settled(strlit "out")out/\ Yj settled out 0=panSem.Word left/\ Yj settled out 56=panSem.Word bank/\ reached Yag s(YadJ charge_tail)charge/\ Ya charge(strlit "used_before_refund") (gas-left-bank)%w/\ Ya charge(strlit "out")out/\Yj charge out 72=panSem.Word delta/\ eval charge(RField 1(loc "intrinsic"))=Some(ValWord state_fee) /\ Ya charge(strlit "tx_state_gas_nat") (YlLS(state_fee+delta)%w) /\ evaluate(YadJ charge_tail,charge)=(Some(panSem.Return ret),last).
Proof.
intro Run;destruct(checked_prefix _ _ _ _ settlement_path _ _ _ _ _(reached_root _ s)Run)as(u&z&R&_&D).
destruct(YC4 _ _ _ _ _ _ _ _ _ R D)as(v&endst&V&_&Reach&Tail).
destruct(Yx1 _ _ _ _ V)as(used& ->).
destruct(Ya8Z _ _ _ _ V)as(mid&bank&A&B& ->).
destruct(Ya8Z _ _ _ _ A)as(gas&left&G&L& ->).
destruct(FLOOKUP(locals u)(strlit "out"))as[[[out]| | ]|]eqn:Ptr;try solve[unfold Yana,increment in L;cbn[eval extra.OPT_MMAP is_wf_shape]in L;rewrite Ptr in L;discriminate].
destruct(checked_prefix _ _ _ _ YlLb _ _ _ _ _ Reach Tail)as(b&z1&At&Kept&Raw).
assert(Out:Ya b(strlit "out")out).
{ unfold Ya;rewrite(Kept _(or_intror(or_introl eq_refl)));cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ptr. }
destruct(YC4 _ _ _ _ _ _ _ _ _ At Raw)as(val&z2&Add&_&Next&Run2).
destruct(YBi _ _ _ _ Add)as(fee&delta&Fee&DeltaRead& ->).
pose proof(Ym0 _ _ _ _(Ybh b _ _(n2w 72)Out)DeltaRead)as Cell.
destruct(YC4 _ _ _ _ _ _ _ _ _ Next Run2)as(v&last&Val&_&SeqAt&Run3).
unfold loc in Val;cbn[eval set_var set_locals locals]in Val;rewrite FLOOKUP_UPDATE in Val.
change(Some(ValWord(fee+delta)%w)=Some v)in Val;injection Val as<-.
destruct(YaE YlLY _ _ _ _ eq_refl Run3)as(charge&Clip&End).
destruct(YlLc(set_var(strlit "tx_state_gas_nat")(ValWord(fee+delta)%w)(set_var(strlit "tx_state_gas")(ValWord(fee+delta)%w)b))charge(fee+delta)%w ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Clip)as(Sg&Mem&Slots).
exists u,charge,last,out,gas,left,bank,fee,delta;repeat first[assumption|split].
- exact(Ym0 _ _ _ _(Ybh u _ _(n2w 0)Ptr)L).
- exact(Ym0 _ _ _ _(Ybh u _ _(n2w 56)Ptr)B).
- eapply reached_child;[exact SeqAt|apply seq_right_run;exact Clip].
- unfold Ya;rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(FLOOKUP(locals b)(strlit "used_before_refund")=Some(ValWord(gas-left-bank)%w));rewrite(Kept _(or_introl eq_refl));cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out.
- unfold Yj;rewrite Mem;exact Cell.
- unfold loc;cbn[eval];rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fee.
Qed.
End Qdcs.
Module Qdct.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN Qdc Qdcn QbX Qdcp.
Local Opaque evaluate Yi.
Import Qdcn.
Definition on_return(gas left bank intrinsic regular fee delta:word 64):=w2n fee=w2n intrinsic-w2n regular/\ w2n bank<=w2n(YadP gas intrinsic regular)+w2n intrinsic/\ w2n left+w2n bank<=w2n gas/\ exists spill,w2n left+spill<=w2n(YadO gas intrinsic regular)+w2n regular/\ (delta+bank)%w=n2w(w2n(YadP gas intrinsic regular)+spill).
Lemma YlLe gas left bank intrinsic regular fee delta:on_return gas left bank intrinsic regular fee delta ->YlLV gas left bank intrinsic regular(YlLS(fee+delta)%w).
Proof.
intros(E&B&L&spill&Rem&S).
split;[exact B|split;[exact L|exists spill,(fee+delta)%w;split;[exact Rem|split;[|reflexivity]]]].
rewrite<-WORD_ADD_ASSOC,S.
rewrite<- (n2w_w2n fee)at 1;rewrite word_add_n2w,E;f_equal;lia.
Qed.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End Rows.
End Qdct.
Module Qdcu.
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
Import QT QN QJ QDM QbX QaA Qap Qaj Qac QQ Qas Qai Qc4 Qaa Qak QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q9F Qvb Qdcp QZ QaZS Qmr Qik Qag.
Theorem YlLf {F}(start s t:state 64 F)lower k:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdM s ->lower<=clock s ->evaluate(YdM,s)=(None,t) ->source_work YF YdM s=Some k ->exists entry z rv,reached YdM s Yag entry/\ evaluate(Yag,entry)=(Some(panSem.Return rv),z) /\ (forall bo a b,counters entry bo a b<->counters s bo a b) /\Yx t=Yx z.
Proof.
intros M B Prior Saved At Time Run Work.
destruct(YST Yevf YdM start s lower decoder_after_block_record M B Prior Saved At Time)as(bo&initial&Bo&_).
destruct(Yevg start s lower bo M B Prior Saved At Time Bo)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yahi s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&rv&cost&proc&Decode&_&_&Dom&Code&InMem&OutMem&EndMem&Exec&_&_&Reach&_).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaH d hp fp sp)by(unfold YaH;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
assert(Ge:FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo)).
{ rewrite(f_equal snd OutMem:globals en=globals dz).
rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,d)(proj1 Md)(eq_refl:keeps_key(strlit "bo")Ycvc Ym3=true)_ _ Decode).
rewrite<-(f_equal snd InMem:globals d=globals s)in Bo;exact Bo. }
assert(Con:forall off,off+8<=88 ->Yj en bo off=Yj s bo off).
{ intros off Small;unfold Yj.
destruct(Ycpo d dz hp fp sp tx(bo+n2w off)%w Md Pd Ord ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g(bo+n2w off)%w)InMem). }
intros p a b;unfold counters;rewrite Ge,Bo;split;intros(H&A&B0);injection H as<-; [rewrite(Con 0 ltac:(lia))in A;rewrite(Con 8 ltac:(lia))in B0|rewrite(Con 0 ltac:(lia)),(Con 8 ltac:(lia))];auto.
Qed.
End Qdcu.
Module Qdcv.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qdb QJ QaN Qdcm Qak QbX QG Qdcp.
Local Opaque evaluate Yi.
Import Parameters.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition body_tail:=forall entry z ret pay last v fin bo a b,reached QG.entry_call start Yag entry ->evaluate(Yag,entry)=(Some(panSem.Return ret),z) ->reached Yag entry(YadJ charge_tail)pay ->evaluate(YadJ charge_tail,pay)=(Some(panSem.Return ret),last) ->reached(YadJ charge_tail)pay charge_tail v ->evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->counters v bo a b ->counters z bo a b.
Definition funded(s:state 64 F)fuel:=exists bo a b,counters s bo a b/\ w2n a<=limit/\ w2n b<=limit/\ allowance limit a b<=fuel.
End LocalCharge.
End Qdcv.
Module Qdcw.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN QbX.
Local Opaque evaluate Yi.
Import Parameters.
Import QVQ.
Import extra.
Lemma YlLg {F}(s t:state 64 F):evaluate(YdM,dec_clock s)=(None,t) ->2<=clock s.
Proof.
intros E;destruct(N.eq_dec(clock(dec_clock s))0)as[Zero|Pos];[|change(clock s-1<>0)in Pos;lia].
unfold YdM in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
rewrite Zero in E;discriminate E.
Qed.
Section History.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End History.
End Qdcw.
Module Qdcx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qdb QJ QaN Qdc Qdcm QXh Qak QbX QaA Qap QG Qdcp Qaf QQ QY QU.
Local Opaque evaluate Yi.
Import Qdcs.
Import Parameters.
Import Qdct Qdcu Qdcv QVQ QaW Qai.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition live_inputs:=forall st entry z ret bo a b settled pay last out gas left bank fee delta floor,reached QG.entry_call start YdM st ->reached YdM st Yag entry ->evaluate(Yag,entry)=(Some(panSem.Return ret),z) ->2<=clock z ->counters entry bo a b ->w2n a<=limit ->w2n b<=limit ->reached Yag entry(YadJ charge_tail)pay ->evaluate(YadJ charge_tail,pay)=(Some(panSem.Return ret),last) ->reached Yag entry Yand settled ->Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->Yj settled out 0=panSem.Word left ->Yj settled out 56=panSem.Word bank ->Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->Ya pay(strlit "out")out ->Yj pay out 72=panSem.Word delta ->eval pay(RField 1(loc "intrinsic"))=Some(ValWord fee) ->eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->exists intrinsic regular,counters pay bo a b/\YlLQ limit a b gas/\ w2n intrinsic<=w2n gas/\w2n regular<=w2n intrinsic/\w2n regular<=16777216/\ w2n floor<=YlLP gas/\on_return gas left bank intrinsic regular fee delta/\ debit st(w2n(YadO gas intrinsic regular)-w2n left).
Definition YlLh:=forall entry z ret pay last v fin bo a b,reached QG.entry_call start Yag entry ->evaluate(Yag,entry)=(Some(panSem.Return ret),z) ->2<=clock z ->reached Yag entry(YadJ charge_tail)pay ->evaluate(YadJ charge_tail,pay)=(Some(panSem.Return ret),last) ->reached(YadJ charge_tail)pay charge_tail v ->evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->counters v bo a b ->counters z bo a b.
Theorem live_iteration:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->limit<=200000000 ->YlLh ->live_inputs ->forall s t fuel,funded limit s fuel ->reached QG.entry_call start YdM(dec_clock s) ->evaluate(YdM,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ funded limit t(fuel-used).
Proof.
intros M Base Prior Saved Cap Post Inputs s t fuel(bo&a&b&Old&La&Lb&R)Row E Time.
destruct(YaD YF YdM(dec_clock s))as(k&W).
destruct(YlLf _ _ _ _ _ M Base Prior Saved Row(N.le_0_l _)E W)as(entry&z&ret&Hit&Run&Keep&EndMem).
pose proof(YaP _ _ _ _ Hit)as Tz;rewrite E,Run in Tz;change(clock t<=clock z)in Tz.
assert(Live:2<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Row Hit)as At.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YlLd _ _ _ Run)as(settled&pay&last&out&gas&left&bank&fee&delta&Rset&G&O&L&B&P&Gross&Op&Delta&Fee&State&Body).
pose proof(YJ _ _ C _ _ P)as Cp.
destruct(Yanf _ _ _ Cp Body)as(sg&floor&_&Floor).
destruct(Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row Hit Run Live(proj2(Keep bo a b)Old)La Lb P Body Rset G O L B Gross Op Delta Fee Floor)as(intrinsic&regular&Pair&Room&Paid&Part&Reg&Min&Bank&D).
destruct(YlLW _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap Room Paid Part Reg Min(YlLe _ _ _ _ _ _ _ Bank)Cp Pair Gross State Floor Body)as(v&fin&x&y&Next&End&After&Small&X&Y&Sum).
exists(w2n(YadO gas intrinsic regular)-w2n left);split;[exact Small|split;[lia|split;[exact D|]]].
exists bo,x,y;split;[|split;[exact X|split;[exact Y|lia]]].
unfold counters,Yj;rewrite(f_equal fst EndMem:memory t=memory z),(f_equal snd EndMem:globals t=globals z).
exact(Post _ _ _ _ _ _ _ _ _ _ At Run Live P Body Next End After).
Qed.
End LocalCharge.
End Qdcx.
Module Qdcy.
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
Import alignment.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBH Q5u QahO QVr QWz Q33 Q18 QSA QXk QUT QEl QF2 Qwg QQt Qrq Qd7A QcH2 Qcm7 QaY7 Q1R Q2u QWS QYu Q2I QTd Q3b QVt Q4x Q22 QSP QiH QmM Qpv QJq Q2V Que QYm QHI QBQ Qcrd Qcso Qcra QZQ ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqu Qcqw Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W Qaec QcXa ReceiptHistoryRelocationStep Qcqt Q8e Qcqp Qcqv Qcrc Qav5 Qb7n QbZv QtL QqC Qw9 Q1Q QzZ QSE Qcmt Qciu Qmi QcnU QMq QfA QAj QE3 QD1 QHG Q6d Qcs8 QcU Qd1F QuC Qd0t Qd0q Q1J QIH QxU QVQ QJd Qyl QOH QQg QbKS QSD QKw QIc QKG QKo QwG QDv QGM QCH LowCells QJn QJ9 QLd QKk QEz QDu QK5 QK6 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QLr QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 LinRel LinDom QAA QIe QEL QJg QKl RmdEffect ShaEffect QOC QOf QCz Qkq QDr QLG QCA Qww Qm6 FirstDirectRows QSz QjZ QCy QRp QvH QA1 Qb14 Qb16 QiG QkZ Qb3g Qars QatT QBq QbJB QIm Qb1e Qb1h Qb1a QE7 QEg Qkz QHq QbJp QbK7 QbJw QbJy QbEa QbEs Qp5 QZA Q7X QyQ Qvv QFK Qb0l QbCW QbCa QbCZ QbCm Qet QbCs QjA Qgv QXi QhS Qeg Qms Qhi Qj0 Qh8 Qdr Qp8 Qb2u Qadt Qf1 Qva QdP QfC QUR QDw QRx Qxp QZ6 QgA QmF Q2b Qng QPW Q1B QbF4 QO2 QPC Qof Qsu QBm Qcw QUU Qj5 Qa9F QEN Qa3D QPa Qarf QbCR QbCg QbDQ QbDU QV5 Q4O QPh Qnr QD2 Qr6 QadT Qwf QtQ Qgi QbCA QbD4 Q8R QfJ QkI QbF Qfp QhC Qjd Qjt Qaqt QjS QAk Qkh Qfq QnV QK1 QIs Q0g QaR QO7 QCE QlW MessageFields QGW QbY QSX Qbr Qha QUg Qfx QaCl QgU QhK Qke QaMp QWs Qaqz Q7y QaT QrT QDB QbIW Qhl QpX ProtectedGlobal Qau Qa7 Qlf Qgq QcF QHn Qat QcDN QaX Qom QqB Qiq Qao FrameIterationWork RunInvCont SiteEm PlacedSites Qro HandlerFam3 Qul CoreSites2 QuG QjF Qn5 Qa6 QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qdu Qj6 QbJ QDC Q6q Qe3 QiY Qc4 QaN Qak Qbs QSM Qxe QeN QcK QiQ QbO QbX Qqm SiteTracker Qab QaMx Qa5 QaI Qer Qa3 QT QN QJ Qg1 Qmo QdEv QdEt Qtm.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QdFj.
Local Example low_index_path:prefix_target(encoder_mark false)[strlit "index"]Yag=Some YxI.
Proof. vm_compute;reflexivity. Qed.
End Qdcy.
Module Qdcz.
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
Import alignment.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBH Q5u QahO QVr QWz Q33 Q18 QSA QXk QUT QEl QF2 Qwg QQt Qrq Qd7A QcH2 Qcm7 QaY7 Q1R Q2u QWS QYu Q2I QTd Q3b QVt Q4x Q22 QSP QiH QmM Qpv QJq Q2V Que QYm QHI QBQ Qcrd Qcso Qcra QZQ ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqu Qcqw Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W Qaec QcXa ReceiptHistoryRelocationStep Qcqt Q8e Qcqp Qcqv Qcrc Qav5 Qb7n QbZv QtL QqC Qw9 Q1Q QzZ QSE Qcmt Qciu Qmi QcnU QMq QfA QAj QE3 QD1 QHG Q6d Qcs8 QcU Qd1F QuC Qd0t Qd0q Q1J QIH QxU QVQ QJd Qyl QOH QQg QbKS QSD QKw QIc QKG QKo QwG QDv QGM QCH LowCells QJn QJ9 QLd QKk QEz QDu QK5 QK6 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QLr QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 LinRel LinDom QAA QIe QEL QJg QKl RmdEffect ShaEffect QOC QOf QCz Qkq QDr QLG QCA Qww Qm6 FirstDirectRows QSz QjZ QCy QRp QvH QA1 Qb14 Qb16 QiG QkZ Qb3g Qars QatT QBq QbJB QIm Qb1e Qb1h Qb1a QE7 QEg Qkz QHq QbJp QbK7 QbJw QbJy QbEa QbEs Qp5 QZA Q7X QyQ Qvv QFK Qb0l QbCW QbCa QbCZ QbCm Qet QbCs QjA Qgv QXi QhS Qeg Qms Qhi Qj0 Qh8 Qdr Qp8 Qb2u Qadt Qf1 Qva QdP QfC QUR QDw QRx Qxp QZ6 QgA QmF Q2b Qng QPW Q1B QbF4 QO2 QPC Qof Qsu QBm Qcw QUU Qj5 Qa9F QEN Qa3D QPa Qarf QbCR QbCg QbDQ QbDU QV5 Q4O QPh Qnr QD2 Qr6 QadT Qwf QtQ Qgi QbCA QbD4 Q8R QfJ QkI QbF Qfp QhC Qjd Qjt Qaqt QjS QAk Qkh Qfq QnV QK1 QIs Q0g QaR QO7 QCE QlW MessageFields QGW QbY QSX Qbr Qha QUg Qfx QaCl QgU QhK Qke QaMp QWs Qaqz Q7y QaT QrT QDB QbIW Qhl QpX ProtectedGlobal Qau Qa7 Qlf Qgq QcF QHn Qat QcDN QaX Qom QqB Qiq Qao FrameIterationWork RunInvCont SiteEm PlacedSites Qro HandlerFam3 Qul CoreSites2 QuG QjF Qn5 Qa6 QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qdu Qj6 QbJ QDC Q6q Qe3 QiY Qc4 QaN Qak Qbs QSM Qxe QeN QcK QiQ QbO QbX Qqm SiteTracker Qab QaMx Qa5 QaI Qer Qa3 QT QN QJ Qg1 Qmo QdEv QdEt Qtm.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QdFj.
Local Example low_index_path:prefix_target(encoder_mark false)[strlit "index"]Yag=Some YxI.
Proof. vm_compute;reflexivity. Qed.
End Qdcz.
Module Qdd0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN QbX.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End LocalCharge.
End Qdd0.
Module Qdd1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN QbX.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N).
Variable debit:state 64 F ->N ->Prop.
End LocalCharge.
End Qdd1.
Module Qdd2.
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
Import alignment.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBH Q5u QahO QVr QWz Q33 Q18 QSA QXk QUT QEl QF2 Qwg QQt Qrq Qd7A QcH2 Qcm7 QaY7 Q1R Q2u QWS QYu Q2I QTd Q3b QVt Q4x Q22 QSP QiH QmM Qpv QJq Q2V Que QYm QHI QBQ Qcrd Qcso Qcra QZQ ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqu Qcqw Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W Qaec QcXa ReceiptHistoryRelocationStep Qcqt Q8e Qcqp Qcqv Qcrc Qav5 Qb7n QbZv QtL QqC Qw9 Q1Q QzZ QSE Qcmt Qciu Qmi QcnU QMq QfA QAj QE3 QD1 QHG Q6d Qcs8 QcU Qd1F QuC Qd0t Qd0q QIH QVQ QJd Qyl QOH QQg QbKS QSD QKw QIc QKG QKo QwG QDv QGM QCH LowCells QJn QJ9 QLd QKk QEz QDu QK5 QK6 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QLr QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 LinRel LinDom QAA QIe QEL QJg QKl RmdEffect ShaEffect QOC QOf QCz Qkq QDr QLG QCA Qww Qm6 FirstDirectRows QSz QjZ QCy QRp QvH QA1 Qb14 Qb16 QiG QkZ Qb3g Qars QatT QBq QbJB QIm Qb1e Qb1h Qb1a QE7 QEg Qkz QHq QbJp QbK7 QbJw QbJy QbEa QbEs Qp5 QZA Q7X QyQ Qvv QFK Qb0l QbCW QbCa QbCZ QbCm Qet QbCs QjA Qgv QXi QhS Qeg Qms Qhi Qj0 Qh8 Qdr Qp8 Qb2u Qadt Qf1 Qva QdP QfC QUR QDw QRx Qxp QZ6 QgA QmF Q2b Qng QPW Q1B QbF4 QO2 QPC Qof Qsu QBm Qcw QUU Qj5 Qa9F QEN Qa3D QPa Qarf QbCR QbCg QbDQ QbDU QV5 Q4O QPh Qnr QD2 Qr6 QadT Qwf QtQ Qgi QbCA QbD4 Q8R QfJ QkI QbF Qfp QhC Qjd Qjt Qaqt QjS QAk Qkh Qfq QnV QK1 QIs Q0g QaR QO7 QCE QlW MessageFields QGW QbY QSX Qbr Qha QUg Qfx QaCl QgU QhK Qke QaMp QWs Qaqz Q7y QaT QrT QDB QbIW Qhl QpX ProtectedGlobal Qau Qa7 Qlf Qgq QcF QHn Qat QcDN QaX Qom QqB Qiq Qao FrameIterationWork RunInvCont SiteEm PlacedSites Qro HandlerFam3 Qul CoreSites2 QuG QjF Qn5 Qa6 QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qdu Qj6 QbJ QDC Q6q Qe3 QiY Qc4 QaN Qbs QSM Qxe QeN QcK QiQ QbO QbX Qqm SiteTracker Qab QaMx Qa5 QaI Qer Qa3 QT QN QJ Qg1 Qmo QdEv QdEt Qtm.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  End Qdd2.
Module Qdd3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN QbX.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import ProtectedGlobal.
Import SourceSemantics.
Local Opaque guestAst.
Section Reads.
Context {F:Type} (start:state 64 F) (limit:N).
End Reads.
End Qdd3.
Module Qdd4.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qav QT QWH.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_suffix_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_suffix_spine b|Dec _ _ _ b=>checked_suffix_spine b|DecCall _ _ f _ b=>allowed f&&checked_suffix_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
End Spine.
Import words.
Import string.
Import QbX Qab.
Open Scope N_scope.
End Qdd4.
Module Qdd5.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qav QT QWH.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint gas_spine(p:prog 64):bool:=if mark p then match p with Dec _ _ _ b=>excludes_site mark allowed b|DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&gas_spine b|Dec _ _ _ b=>gas_spine b|DecCall _ _ f _ b=>allowed f&&gas_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
End Spine.
Import words.
Import string.
Import QbX Qak Qab.
Open Scope N_scope.
Import Qa3D Qdd4 Qb35.
Definition YlLi(p:prog 64):=match p with|Dec k _ _(DecCall n _ _ _ _)=>bool_decide(k=strlit "gas") &&bool_decide(n=strlit "egf")|_=>false end.
Definition YlLj:=Dec(strlit "gas")One YadG after_gas.
End Qdd5.
Module Qdd6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QN QJ QaT Qau Qat Qab QaP.
Import panLang.
Import QT.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QHG QiG QUL.
Import extra.
Import SiteTracker QbJ.
Import QIY.
Import QRv QHG Qp8 QUL QJ QN QT Qak QbX Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QN QT QJ.
Import QHG Qak Qol QcGB.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfu "price")YeU(Ydm false)=Some Yf1/\ spine_slot YeU(strlit "tx")(Ydm false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Import Qdd5 Q1Q.
End Qdd6.
Module Qdd7.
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
Import Qc3f QSE QbX QT QU QH3 Qpl QtM QcHx QJ Qab QXx QN QcI0 QcI4 Q7H Q2M QKZ Qc3e QkH QZ QiG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUK Q6c Q97 QSV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdOi.
Import Qbs QER QaP Qdr QN QJ QaT Qau Qat QZ Qab QU ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QdaU.
Definition funded_count {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,Ya u(strlit "tx")tx/\priced_rows u tx/\Yj u tx 0<>panSem.Word(n2w 0) /\Yj u tx 216=panSem.Word(n2w m)).
Import QaN.
End Qdd7.
Module Qdd8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qdb QJ QaN Qak QbX QU.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import QVQ.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
Definition YlLk(s t:machine) (r g:word 64):Prop:=evaluate(YdM,dec_clock s)=(None,t) /\ exists entry z ret pay last gross floor,reached YdM(dec_clock s)Yag entry/\ evaluate(Yag,entry)=(Some(panSem.Return ret),z) /\ reached Yag entry(YadJ charge_tail)pay/\ evaluate(YadJ charge_tail,pay)=(Some(panSem.Return ret),last) /\ Ya pay(strlit "used_before_refund")gross/\ Ya pay(strlit "tx_state_gas_nat")g/\ eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) /\ r=YTc false(gross-g)%w floor.
Inductive charge_trace(initial:machine):machine ->list(word 64*word 64) ->Prop:= |gas_nil:charge_trace initial initial nil|gas_next s t rs r g:charge_trace initial s rs ->YlLk s t r g ->charge_trace initial t((r,g)::rs).
Fixpoint total(project:(word 64*word 64)->word 64) (rs:list(word 64*word 64)):word 64:=match rs with nil=>n2w 0|cons item tail=>(total project tail+project item)%w end.
End Qdd8.
Module Qdd9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN QbX.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import QVQ Qdd8.
Fixpoint nat_total(project:(word 64*word 64)->word 64) (rs:list(word 64*word 64)):N:=match rs with nil=>0|cons item tail=>nat_total project tail+w2n(project item)end.
End Qdd9.
Module QddA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN QbX.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Import Qdd8 QVQ.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
  End QddA.
Module QddB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC Qmr QJ Qaw QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que Qw9 Qb2 Qf3 QiG QwK Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeN QJ SiteTracker QG QQ QN QT Qaw Qai.
Import QbN QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP QYP QYT.
Import QYu ProtectedGlobal Qbj.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QdT QYH QBQ QcsZ Quo QsG Qma QLP.
Import alist.
Import Qdz QeO QoC.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ QaT Qau Qat Qab Qac QaP Qaw Qbj QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Qev QbX Qmr QbV.
Import extra.
Import SiteTracker QbJ.
Import Qb2l Qp8 Qaw Qah QaJ Qdz QqP Qma Qvt QCW QeS Qab QiG QaN Qat QG QN QT QJ QQ Qac.
Import QHG Qak Qai QbX Qmr QbV Qcsc Qcsa Qcsh Qrv Qcsg QzE.
Import QctC Qcsv QEe Q7T QR1 QvO Qcsx QBQ Qzh QVT Qzg Qns Qmi Qcsu QaX QctD QzE.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QR1 QZq QEe QcvA QzE QYm.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qaw Qah QaJ QQ Qai QJ QoC QN QG Qak Qac Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QctD QctC Qns Qmi QcvB Qrv.
Import Qcsn Qcsh QFD QzS QbV QaJ.
Import Lia.
Import Ast HostMemory.
Import QcU QBQ Q9y QEe QVT QvO Q7T QcvD QcvE QET Quo Qma QqC QsG.
Import Qw9 QiG QzE.
Import QbO Q1Q.
Import Qtm QPq Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QOy QMq QoC.
Import QrH.
Import QUE QDb Qcs8 Q6d Qcs3 Qcs6 Qcri QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh QcvB QcvC Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 Qai5 Qbs QaI Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QG QbN Qak QQ Qgj QaX Qac Qah QaT Qaw QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qr3 Qfp Qfx Qbj Qao.
Import Qet QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ.
Import QaT.
Import Qr3.
Import QbJ QaX.
Import QaJ QN1 Qb0z Qaw Qat Qbj QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QN QG.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF QbV Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qbj Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qaw Qke QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QbN QIH QJd QG QdT Qb2 QaI QT Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qai Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG QuH.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp Qhi Qhl Qj0 QBb Qah Qaw Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab Qak.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac Qbj.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qgq QbN QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Qaw.
Import Q73 Qbj QbRb Qac Qah.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak QqA Qht QaJ QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab Qac QgA QfJ QmF Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx QiG QbV Qcpa.
Import QfA Qeg Qyj QaN Qc4 ProtectedGlobal QbN Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QQ QN QT QJ QaJ QeS Qev Qdr Qab Qdz QaP QEx Qau Qiq Qat QG Qai QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QLP QeO QdT QoC QbX QqP Qma QTp.
Import QQ1 QcqF QwK QiG QcqB QcqC.
Import Qmr QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi.
Import Qcpo Qsf QcvA QPS QcqA.
Import Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm QTp QdDc Qab Qcsn Qcsh QcvB QcvC Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 QdE7 QdED QbN QIH QJd QbV QdbK QdbL QdGW QdGY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbX Qmr QaX QoC QVQ QVe QaR QbN Qab QaJ QLP QIC QdcX QdcY Qdck QuH QdbK.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbO start high.
Hypothesis Txs:Yfx start lower.
Hypothesis TxLow:QdbK.transaction_low_words start lower.
Theorem transaction_code_db en:reached root start Yag en ->lower<=clock en ->code_db start en.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U0 P0)as(U&P).
pose proof(Yab _ _ _ D)as Base.
destruct(Ycoj start en M Root)as(u&Site&Called&_).
assert(Fen:Yl en=Yl u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yeej start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Ycos _ _ _ Hist)as Loop0.
pose proof(Yay _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ QdbK.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yl v=Yl u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yl v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Ym3 a ->evaluate(Ym3,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yag a ->evaluate(Yag,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(QdbK.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(Yeek start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Ym3(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
pose proof State as(((CatS&_) &_) &_).
refine(code_after_beacon input ctxt s0 k b sys lower en cell D U P Rb First TimeSys _ _ Ws _ _ Keep).
- exact(eq_trans(proj2 Men)(eq_sym(proj2(path_mapped _ _ _ _ M Rb)))).
- exact(eq_trans(QuH.reached_byte_order _ _ _ _ Root)(eq_sym(QuH.reached_byte_order _ _ _ _ Rb))).
- now rewrite WsEn,Ws.
- rewrite Bs;exact(proj1(proj1 CatS)).
Qed.
End Loop.
End QddB.
Module QddC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaN Qak QbX QG.
Local Opaque evaluate Yi.
Import Parameters.
Import QcN Qdq Qfe Qaw QcH Qb6.
Import GasLimit.
Import QbV Qdd8 QVQ.
Local Abbreviation machine:= (state 64 HostMemory.HostMemory).
Import QddA QaJ QdcX QddB Qdcl.
Theorem transaction_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start Yag en ->2<=clock en ->code_db start en).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YcE input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(YeR input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb _ M Base(Ygc _(proj1 M)Pairs))as[U P].
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
intros start en Site Time.
pose proof(Yay _ _ _ _ Site)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
exact(transaction_code_db input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdcl.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Site Time).
Qed.
End QddC.
Module QddD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC Qmr QJ Qaw QaJ Qai Qab QQ QG QN QT Qac Qag Qev QkZ Que Qw9 Qb2 Qf3 Qar Qcb QiG QwK Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeN QJ SiteTracker QG QQ QN QT QY Qaw Qai QcH Qb6.
Import QbN Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP QYP QYT.
Import QYu ProtectedGlobal Qbj Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe Qk4 QdT QYH QBQ QcsZ Qa4 Quo QsG Qma QLP.
Import alist.
Import Qdz QeO QoC.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ QY QaT Qau Qar Qat Qab Qac QaP Qaw Qbj QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Qev QbX Qmr Qcb Qag QbV.
Import extra.
Import SiteTracker QbJ.
Import Qag Qb2l Qp8 Qaw Qah QaJ Qdz QqP Qma Qvt QCW QeS Qab QiG QaN Qa4 Qat QG QN QT QJ QQ Qac QY.
Import QHG Qak Qcb Qai QbX Qmr QbV Qcsc Qcsa Qcsh Qrv Qcsg QzE Qsb.
Import QctC Qcsv QEe Q7T QR1 QvO Qcsx QBQ Qzh QVT Qzg Qns Qmi Qcsu QaX QctD Qsb Qar QzE.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QR1 QZq QEe QcvA QzE QYm.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qag Qaw Qah QaJ QQ Qai QJ QoC QY QN QG Qak Qac Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QctD QctC Qns Qmi QcvB Qrv.
Import Qcsn Qcsh QFD QzS QbV QaJ QY Q8T.
Import Lia.
Import Ast HostMemory.
Import QcU QBQ Q9y QEe QVT QvO Q7T QcvD QcvE QET Quo Qma QqC QsG.
Import Qw9 QiG QzE.
Import QbO Q1Q.
Import Qtm QPq Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QOy QMq QoC.
Import QrH.
Import QUE QDb Qcs8 Q6d Qcs3 Qcs6 Qcri QVG Qcrg QDa QcqI QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh QcvB QcvC Qsb Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 Qai5 Qk4 Qbs QaI Qai.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Import QG QbN Qak QQ QY Qgj QaX Qa4 Qac Qah QaT Qaw QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 Qar QbJ Qr3 Qfp Qfx Qbj Qao.
Import Qet QbY QaP Qcb Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ Qcb Qar.
Import Qag.
Import QaT.
Import Qr3.
Import QbJ QaX.
Import QaJ QN1 Qb0z Qaw Qat Qbj QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QY QN QG.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qk4 Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qcb Qpe Q0K QlO QhE Qjw QcU Qj1 QcF QbV Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1 Qb6.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import QcH Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qa4 Qbj Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qaw Qke QBE Qsu Qag Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QbN QIH QJd QG QdT Qb2 QaI QT Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV Qb6 QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG QuH.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp QcH Qhi Qhl Qj0 QBb Qah Qaw Qfp QTO Qf1 QbJ QqB Qha Qa7 Qar Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab Qak.
Import Qao FrameIterationWork.
Import QY Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac Qbj.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qgq QbN QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qgj Qa4 QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import QcH Qb6 Qaw.
Import Q73 Qbj QbRb Qac Qah Qag.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG.
Import Qag Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak QqA Qht QaJ QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY Qjv QkI Qab Qac QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qsd Qb6 Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qqg Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx Qk4 QiG QbV Qcpa.
Import QfA Qeg Qyj QaN Qc4 ProtectedGlobal QbN Qgj QaX Qa4 QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qag Qah Qaw.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qcb QUI Qvt Qak Qac QQ QN QT QJ QaJ QeS Qev Qdr Qab Qdz QaP QEx Qau Qar Qiq Qat QG QY Qai QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QLP QeO QdT QoC QbX QqP Qma QTp.
Import QQ1 QcqF QwK QiG QcqB QcqC.
Import Qmr QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi.
Import Qcpo Qsf QcvA QPS QcqA.
Import Qcb Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA Qar ProtectedGlobal Qag.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm QTp Qk4 QdDc Qab Qcsn Qcsh QcvB QcvC Qsb Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 QdE7 QdED QbN QIH QJd QbV QdbK QdbL QdGW QdGY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbX Qmr QaX QoC QVQ QVe QY QaR QbN Qab QaJ QLP QIC QdcX QdcY QuH QdbK Qdcl QddC Qa4 QOJ Q8T QzS QcqI Qsb QdcW Qag QcN Qdq Qfe Qaw QcH Qb6 Qk4.
Import Qdcl.LowPrice Qdcl.LowSite.
Example invoke_pins:keeps_key(strlit "ws")past_start Yag=true/\keeps_key(strlit "bs")past_start Yag=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbO start high.
Hypothesis Txs:Yfx start lower.
Hypothesis TxLow:QdbK.transaction_low_words start lower.
Theorem transaction_code_context en:reached root start Yag en ->lower<=clock en ->exists b bo arr pl rows n bs cell,reached root start YaO b/\ YbR b bo arr pl rows n bs cell/\YkX start bo pl bs cell/\ count_state start en bo arr pl rows n bs cell/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell) /\ w2n cell+128<=w2n bs.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U0 P0)as(U&P).
pose proof(Yab _ _ _ D)as Base.
destruct(Ycoj start en M Root)as(u&Site&Called&_).
assert(Fen:Yl en=Yl u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yeej start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Ycos _ _ _ Hist)as Loop0.
pose proof(Yay _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ QdbK.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yl v=Yl u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yl v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Ym3 a ->evaluate(Ym3,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yag a ->evaluate(Yag,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(QdbK.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(Yeek start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Ym3(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
exists b,bo,arr,pl,rows,n,bs,cell.
destruct(proj2 Places)as(b0&At0&Cat0).
pose proof(Yfl start b b0(proj1 M)Rb At0)as<-.
exact(conj Rb(conj Cat0(conj(proj1 Places)(conj State(conj WsEn(proj1(QdbK.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bs(ex_intro _ sys(conj First TimeSys))))))))).
Qed.
End Loop.
Theorem invoke_code_covered:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yag en ->reached Yag en YcO site ->3<=clock site ->code_db start site).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YcE input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(YeR input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb _ M Base(Ygc _(proj1 M)Pairs))as[U P].
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yay _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yay _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdcl.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YMh input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YUj input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yag en YcO sc ->lower+1<=clock sc ->forall a,Ydj start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
refine(code_db_step start en site DB(eq_trans(proj2 Ms)(eq_sym(proj2 Me))) (QuH.reached_byte_order _ _ _ _ Seen) (proj2(Yaj(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen)) (proj2(Yaj(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))_).
intros ws tab W0 T0 b len a[-> ->]InA.
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&_&_&Gap&_).
rewrite WsEn in W0,W1;injection W0 as<-;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
unfold YA in InA.
exact(KeptAll site Seen Ts0 a(QcqI.low_spot_up start tab a Spot(proj1 InA))ltac:(lia)).
Qed.
End QddD.
Module QddE.
Import QhC QtE Qgm QnV.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qak.
Import asm.
Import QU QhK QaN QaX Qa3 Qa6 Qgm Qbb QbJ.
Import Qa4 QHf.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI QG.
Import SourceSemantics.
Import Qak Qag QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qac Qa3 Qx5 QcH Qb6 Qaw Qa4 QU QHf Qfg QcoG QAu QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import Qcy8 Qgm QaX QI3.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdaq QcO Qdq Qfe QcN Qb6 QcH QbV QAu.
Import QdbH QdbI QdbJ QddD QdcX Qag QdcW.
Theorem YlLl:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys wrapper base proc msg,reached QG.entry_call start Yag sys ->reached Yag sys YhF wrapper ->Ya wrapper(strlit "msg")base ->reached Yag sys Ycl proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->forall a,YlH5 start sys a ->w2n a+8<=w2n base+176 ->memory proc a=memory wrapper a).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_)start sys wrapper base proc msg Top Wrapper Name R N Cut a Band Size.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).
destruct(Late(N.le_0_l _))as(_&Setters&Auth&_).
set(lower:=0+1).
pose proof(QdbH.range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YLI start lower M(Yab _ _ _ D)U1 P1)as Sources.
pose proof(QdbI.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)as Deploy.
pose proof(QdbI.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcO u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YOR start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&_&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
refine(proj2(QdbJ.process_exact start sys lower M Top Sources Warm Deploy Child wrapper base Wrapper Name a Size _ proc msg Cut R N)).
intros q u At;destruct Band as(Pl&Lo&Hi).
split;[exact Pl|split;[exact Lo|]].
intros bs Bsu;apply(Hi bs).
destruct code_pins as(_&W&_&K).
rewrite<- (proj2(Yaj(strlit "bs")past_start K _ _ _ _(proj1(path_mapped _ _ _ _ M Top))(proj2 invoke_pins)At)).
exact Bsu.
Qed.
End QddE.
Module QddF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC Qmr QJ Qaa Qaw QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que Qw9 Qb2 Qf3 QZ QiG QwK Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeN QJ SiteTracker QG QQ QN QT Qaw Qai.
Import QbN QZ Qaa QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QdT QYH QBQ QcsZ Quo QsG Qma QLP.
Import alist.
Import Qdz QeO QoC.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ QaT Qau Qat Qaa QZ Qab Qac QaP Qaw QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Qev QbX Qmr QbV.
Import extra.
Import SiteTracker QbJ.
Import Qb2l Qp8 Qaw Qah QaJ Qdz QqP Qma Qvt QCW QZ QeS Qab QiG QaN Qat QG QN QT QJ QQ Qac.
Import QHG Qak Qai QbX Qmr QbV Qcsc Qcsa Qcsh Qrv Qcsg QzE.
Import QctC Qcsv QEe Q7T QR1 QvO Qcsx QBQ Qzh QVT Qzg Qns Qmi Qcsu QaX QctD QzE.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QR1 QZq QEe QcvA QzE QYm.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QZ Qaw Qah QaJ QQ Qai QJ QoC QN QG Qak Qac Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QctD QctC Qns Qmi QcvB Qrv.
Import Qcsn Qcsh QFD QzS QbV QaJ.
Import Lia.
Import Ast HostMemory.
Import QcU QBQ Q9y QEe QVT QvO Q7T QcvD QcvE QET Quo Qma QqC QsG.
Import Qw9 QiG QzE.
Import QbO Q1Q.
Import Qtm QPq Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QOy QMq QoC.
Import QrH.
Import QUE QDb Qcs8 Q6d Qcs3 Qcs6 Qcri QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh QcvB QcvC Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 Qai5 Qbs QaI Qai Qaa.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QG QbN Qak QQ Qgj QaX Qac Qah QaT Qaw QZ QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qr3 Qfp Qfx Qao.
Import Qet QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ.
Import QaT.
Import Qr3.
Import QbJ QaX.
Import QaJ QN1 Qb0z Qaw Qat QZ QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT Qaa Qah QQ QaI Qac Qai QJ Qab QN QG.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF QbV Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qaw Qke QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QbN QIH QJd QG QdT Qb2 QaI QT Qaa Qao QN QQ QZ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qai Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp Qhi Qhl Qj0 QBb Qah Qaw Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ QZ Qfx QaI QJ Qa5 QaR Qab Qak.
Import Qao Qaa FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qgq QbN QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Qaw.
Import Q73 QbRb Qac Qah.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP Qaa QbF Qt4 Qao QtQ.
Import QZ Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak QqA Qht QaJ QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI QZ Qaa Qab Qac QgA QfJ QmF Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx QiG QbV Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QbN Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QQ QN QT QJ QaJ QeS Qev Qdr Qab Qdz QaP QEx Qau Qiq QZ Qaa Qat QG Qai QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QLP QeO QdT QoC QbX QqP Qma QTp.
Import QQ1 QcqF QwK QiG QcqB QcqC.
Import Qmr QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi.
Import Qcpo Qsf QcvA QPS QcqA.
Import QZ Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA Qaa ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm QTp QdDc Qab Qcsn Qcsh QcvB QcvC Qh6 QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 QdE7 QdED QbN QIH QJd QbV QdbK QdbL QdGW QdGY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbX Qmr QaX QoC QVQ QVe QaR QbN Qab QaJ QLP QIC QdcX QdcY QdbK QdDz Qdcj Qaa.
Definition YlLm(start en:S):Prop:=forall ws tab,FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yj en ws 16=panSem.Word tab ->Yk3j start tab.
Section Loop.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbO start high.
Hypothesis Txs:Yfx start lower.
Hypothesis TxLow:QdbK.transaction_low_words start lower.
Theorem YlLn en:reached root start Yag en ->lower<=clock en ->YlLm start en.
Proof.
intros Root Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U0 P0)as(U&P).
pose proof(Yab _ _ _ D)as Base.
destruct(Ycoj start en M Root)as(u&Site&Called&_).
assert(Fen:Yl en=Yl u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yeej start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Ycos _ _ _ Hist)as Loop0.
pose proof(Yay _ _ _ _ Loop0)as Tinit.
destruct(loop_code_seed input ctxt s0 k high D U0 P0 Seeds init R ltac:(lia))as(b&bo&arr&pl&rows&n&bs&cell&Rb&Ws&Bs& (sys&First&TimeSys) &Places&CellBs&SeedCount).
pose proof(proj1 Places)as(b2&_&_&_&_&_&_&_&KeyLo&BoLo).
set(I:=fun u:S=>mapped u/\ QdbK.low_count start b u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yl v=Yl u ->I u ->I v).
{ intros a v Eq(Mu&CountA);split;[change(mapped(Yl v));now rewrite Eq|exact(low_count_frame start bo arr pl rows n bs cell b CellBs BoLo KeyLo a v Mu Eq CountA)]. }
assert(Decode:forall a v ret,reached root start Ym3 a ->evaluate(Ym3,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros a v ret Rd Eval Tv(Mu&CountA);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder start bo arr pl rows n bs cell b CellBs BoLo KeyLo lower M Base U P a v ret Tv Rd Eval CountA)]. }
assert(Body:forall a v ret,reached root start Yag a ->evaluate(Yag,a)=(Some(panSem.Return ret),v) ->lower<=clock v ->I a ->I v).
{ intros e t v Re Eval Tv(Me&Ce&L);split;[exact(YI _ _ _ _ Eval Me)|split;[exact(Txs bo arr pl rows n bs cell e t v Places Re Eval Tv Ce)|exact(QdbK.low_kept_trans start b e t cell L(TxLow bo arr pl rows n bs cell e t v Places Re Eval Tv Ce))]]. }
pose proof(Yeek start lower I Frame Decode Body init head j M R Hist T(conj(path_mapped _ _ _ _ M R)SeedCount))as Ih.
assert(Rd:reached QG.entry_call start Ym3(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
destruct(Frame last en(eq_trans Fen Fu)Iz)as(Men&State&Keep).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D U P(proj1 Places)Root Cut State)as((_&WsEn) &_).
pose proof State as(((CatS&_) &_) &_).
destruct(YlLO input ctxt s0 k b sys lower D U P Rb First TimeSys)as(ws&bs0&lo&hi& (rows0&tab&keys&nodes&order&cap&Link&Low&Gap&Rest) &Wb&_&_&_&_&Hier&_&Spot&_).
rewrite Ws in Wb;injection Wb as<-.
intros x y X Y;rewrite WsEn in X;injection X as<-.
unfold Yj in Y,Link.
rewrite Keep in Y;[rewrite Link in Y;injection Y as<-;exact(Spot _ Low)|apply Spot|];rewrite Yo by(pose proof(w2n_lt cell);pose proof(w2n_lt bs);lia);lia.
Qed.
End Loop.
End QddF.
Module QddG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qaa Qaw QaJ Qab QG QN QT Qac Qag Qev QkZ Que Qw9 Qb2 Qf3 QZ QiG QwK Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import QeN QJ SiteTracker QG QN QT QY Qaw QcH Qb6.
Import QZ Qag Qaa QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QdT QYH QBQ QcsZ Qa4 Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import words alignment.
Import Qdr QG QN QJ QY QaT Qau Qat Qaa QZ Qab Qac QaP Qaw QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG Qev QbX Qag QbV.
Import extra.
Import SiteTracker QbJ.
Import Qag Qb2l Qp8 Qaw QaJ Qdz QqP Qma Qvt QCW QZ QeS Qab QiG QaN Qa4 Qat QG QN QT QJ Qac QY.
Import QHG Qak QbX QbV Qcsc Qcsa Qcsh Qrv Qcsg QzE Qsb.
Import QctC Qcsv QEe Q7T QR1 QvO Qcsx QBQ Qzh QVT Qzg Qns Qmi Qcsu QaX QctD Qsb QzE.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QR1 QZq QEe QcvA QzE QYm.
Import asm.
Import Base.
Import finite_map alist.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import option.
Import panSem.
Import panProps.
Import list.
Import QZ Qag Qaw QaJ QJ QY QN QG Qak Qac Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QctD QctC Qns Qmi QcvB Qrv.
Import Qcsn Qcsh QFD QzS QbV QaJ QY Q8T.
Import Lia.
Import Ast HostMemory.
Import QcU QBQ Q9y QEe QVT QvO Q7T QcvD QcvE QET Quo Qma QqC QsG.
Import Qw9 QiG QzE.
Import QbO Q1Q.
Import Qtm QPq Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QMq.
Import QrH.
Import QUE QDb Qcs8 Q6d Qcs3 Qcs6 Qcri QVG Qcrg QDa QcqI QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh QcvB QcvC Qsb QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 Qbs QaI Qaa.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Import QG Qak QY QaX Qa4 Qac QaT Qaw QZ QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ.
Import Qag.
Import QaT.
Import QbJ QaX.
Import QaJ QN1 Qb0z Qaw Qat QZ QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT Qaa QaI Qac QJ Qab QY QN QG.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF QbV Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1 Qb6.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import QcH Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qa4 Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qaw Qke QBE Qsu Qag Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QdT Qb2 QaI QT Qaa Qao QN QZ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV Qb6 QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp QcH Qhi Qhl Qj0 QBb Qaw Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QZ Qfx QaI QJ Qa5 QaR Qab Qak.
Import Qao Qaa FrameIterationWork.
Import QY Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qa4 QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import QcH Qb6 Qaw.
Import Q73 QbRb Qac Qag.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QCy Qcw QAm QbLX QcZO QcZP Qaa QbF Qt4 Qao QtQ.
Import QZ Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QY QN Qht QG.
Import Qag Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak QqA Qht QaJ QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY Qjv QkI QZ Qaa Qab Qac QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qaw Qh0.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qsd Qb6 Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qqg Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG QbV Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qag Qaw.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QN QT QJ QaJ QeS Qev Qdr Qab Qdz QaP QEx Qau Qiq QZ Qaa Qat QG QY QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h QSE QeO QdT QbX QqP Qma QTp.
Import QQ1 QcqF QwK QiG QcqB QcqC.
Import QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi.
Import Qcpo Qsf QcvA QPS QcqA.
Import QZ Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA Qaa ProtectedGlobal Qag.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm QTp QdDc Qab Qcsn Qcsh QcvB QcvC Qsb QCf QAv QIC QVF QI2 QXZ QdDv QdDz QdE4 QdE0 QdE6 QdE7 QdED QIH QJd QbV QdbK QdbL QdGW QdGY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Import QbX QaX QVQ QY QaR Qab QaJ QIC QdcX QdcY QdbK Qdcl QddC Qa4 QOJ Q8T QzS QcqI Qsb QdcW Qag QcN Qdq Qfe Qaw QcH Qb6.
Import Qdcl.LowPrice Qdcl.LowSite.
Import QddF QddD QdDz.
Theorem YlLo:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yag en ->reached Yag en YcO site ->3<=clock site ->YlLm start site/\ forall ws bs,FLOOKUP(globals site)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->w2n ws+128<=w2n bs).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YcE input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Pairs&_).
destruct(YeR input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Hist&Runs&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb _ M Base(Ygc _(proj1 M)Pairs))as[U P].
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
intros start en site Root Seen Ts0.
pose proof(Yay _ _ _ _ Seen)as TSite.
assert(Time:2<=clock en)by lia.
pose proof(Yay _ _ _ _ Root)as Tick.
destruct(proj2 Hist 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(proj2 Hist 1 U2 P2)as(((Prior&_) &Next) &_).
destruct(Next ltac:(change(1<=k);change(clock en<=k)in Tick;lia))as((Seeds2&_) &_).
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&Work).
destruct(Runs 1 ltac:(change(1<=k);change(clock en<=k)in Tick;lia)U2 P2)as(Returns&_).
pose proof(transaction_code_covered input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good en Root Time)as DB.
destruct(transaction_code_context input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdcl.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as(first&bo&arr&pl&rows&n&bs&cell&Rb&Cat&Places&State&WsEn&Room).
set(lower:=2:N).
pose proof U2 as Uc;pose proof P2 as Pc.
destruct(YMh input ctxt s0 k first bo arr pl rows n bs cell lower en D Uc Pc Rb Cat Root ltac:(try unfold lower in*;lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(payment_history input ctxt s0 k 1 site first en bo arr pl rows n bs cell D Uc Pc Prior(reached_trans _ _ _ _ _ _ Root Seen)ltac:(try unfold lower in*;lia)Rb Cat Root ltac:(try unfold lower in*;lia)State)as(_&Guard).
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D Uc Pc Places Root ltac:(try unfold lower in*;lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof(YUj input ctxt s0 k 1 first en bo arr pl rows n bs cell D Uc Pc Seeds2 Prior Returns Places Rb Cat Root State)as Sites.
destruct Places as(b0&R0&Pl0&_&_&_&CellEnd&_&KeyLo&Order).
pose proof State as(((((_&_&PlBs&_) &_) &CacheEn&Link&Reads&_) &_) &_).
pose proof Cat as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
pose proof(proj1 PlSpot)as Sp.
assert(KeptAll:forall sc,reached Yag en YcO sc ->lower+1<=clock sc ->forall a,Ydj start a ->w2n a+24<=w2n bs ->memory sc a=memory en a).
{ intros sc At Ts.
pose proof(price_low_words input ctxt s0 k first en sc lower bs pl rows n bo arr cell D Uc Pc Root(path_mapped _ _ _ _ M Rb)Seed CellEnd ltac:(try unfold lower in*;lia)Order ltac:(try unfold lower in*;lia)KeyLo KeyEnd Sk Guard)as Price.
destruct(Sites sc At ltac:(try unfold lower in*;lia))as(_&ToSite&_).
exact(site_low_words input ctxt s0 k lower first en sc bo arr pl rows n bs cell rcs D Uc Pc CellEnd Order(path_mapped _ _ _ _ M Rb)Seed Cell Root Guard At(proj2(ToSite CacheEn))Price). }
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Seen)as Ms.
destruct code_pins as(_&W&_&B).
pose proof(YlLn input ctxt s0 k 1 D U1 P1 Seeds Txs(Qdcl.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U2 P2 Seeds2 Prior Returns Work)en Root Time)as O.
pose proof(proj2(Yaj(strlit "ws")past_start W _ _ _ _(proj1 Me)(proj1 invoke_pins)Seen))as Ws.
pose proof(proj2(Yaj(strlit "bs")past_start B _ _ _ _(proj1 Me)(proj2 invoke_pins)Seen))as Bs.
pose proof State as(((Cs&_) &_) &_).
pose proof(proj1(proj1 Cs))as BsEn.
rewrite WsEn in Ws;rewrite BsEn in Bs.
split.
- intros w tb W0 T0;rewrite Ws in W0;injection W0 as<-.
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&_&_&Gap&_).
rewrite WsEn in W1;injection W1 as<-.
assert(Off:w2n(cell+n2w 16)%w=w2n cell+16)by(rewrite Yo by(pose proof(w2n_lt bs);lia);reflexivity).
apply(O cell tb WsEn);unfold Yj in*.
rewrite<-T0;symmetry;apply KeptAll;[exact Seen|exact Ts0|exact(QcqI.low_spot_up start tab1(cell+n2w 16)%w Spot ltac:(lia))|lia].
- intros w b K J;rewrite Ws in K;rewrite Bs in J;injection K as<-;injection J as<-;exact Room.
Qed.
End QddG.
Module QddH.
Import QhC QtE Qba Qgm QnV.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qak.
Import asm.
Import QU QhK QaN QdR QaX Qa3 Qa6 Qgm Qbb QbJ Qba.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qba QG.
Import SourceSemantics.
Import Qak Qag QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QdR QcT8 Qac Qa3 QcH Qb6 Qaw QU Qfg QcoG QAu QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import Qcy8 Qgm QaX QI3.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdaq QcO Qdq Qfe QcN Qb6 QcH QbV QAu.
Import QdbH QdbI QdbJ QddD QdcX Qag QdcW QddE Qar QddG QddF QdDz QuH.
Theorem process_database:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys wrapper base proc msg,reached QG.entry_call start Yag sys ->reached Yag sys YhF wrapper ->Ya wrapper(strlit "msg")base ->reached Yag sys Ycl proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->2<=clock wrapper ->code_db start proc).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YeR(Yae _ _ invoke_code_covered(Yae _ _ YlLo YlLl)))))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Given&Extra&Keep)start sys wrapper base proc msg Top R Msg At N T Tw.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
destruct(Yl25 start sys(proj1 M)Top _ _ _ _ _ _ _ route_callers R Msg eq_refl)as(p&u&Earlier&Call&Seen&Arg&Same).
destruct Call as[<-|[<-|[]]];[destruct(Yl29 start sys(proj1 M)Top u Seen)|].
pose proof(Given sys u Top Seen ltac:(lia))as DB.
destruct(Extra sys u Top Seen ltac:(lia))as(Origin&Room).
pose proof(Qaw.Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(QdbH.range_payload_package input ctxt s0 k 0 D U1 P1 Res u(YOM _ _ Top _ _ Seen)ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&_&Catalog&_).
destruct Catalog as(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&Own&m&first&Named&Warm&_).
unfold Ya in Arg,Named;rewrite Arg in Named;injection Named as<-.
destruct(Own base first Warm)as((hp&os&fs&ws0&_&_&_&BX&XF&FM&_&_&Bkey&_) &_).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
pose proof(proj2(Yaj(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)Seen))as Bs.
refine(code_db_step start u proc DB _ _ _ _ _).
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Seen);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Seen);reflexivity.
- rewrite(proj2(Yaj(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)Seen)).
exact(proj2(Yaj(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)At)).
- rewrite Bs;exact(proj2(Yaj(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)At)).
- intros ws tab Name Link b len a[-> ->]InA.
specialize(Room ws bs Name Bkey).
destruct(Origin ws tab Name Link)as(_&Lo).
destruct DB as(ws1&bs1&tab1&keys&nodes&order&cap&stored&W1&_&T1&_&Spot&Low&_&Gap&_).
rewrite Name in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
unfold YA in InA.
rewrite(Keep sys wrapper base proc msg Top R Msg At N T a);[now rewrite(f_equal fst Same:memory wrapper=memory u)| |lia].
split;[intros pl0 H;specialize(Lo pl0 H);lia|split;[lia|]].
intros bs0 E;rewrite<-Bs,Bkey in E;injection E as<-;lia.
Qed.
End QddH.
