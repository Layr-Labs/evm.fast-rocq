From Candidate Require Import ProofBatch0067 ProofBatch0119 ProofBatch0045 ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0041 ProofBatch0035 ProofBatch0044 ProofBatch0043 ProofBatch0023 ProofBatch0046 ProofBatch0001 ProofBatch0034 ProofBatch0039 ProofBatch0014 ProofBatch0063 ProofBatch0061 ProofBatch0022 ProofBatch0013 ProofBatch0021 ProofBatch0018 ProofBatch0060 ProofBatch0056 ProofBatch0066 ProofBatch0065 ProofBatch0053 ProofBatch0054 ProofBatch0012 ProofBatch0026 ProofBatch0037 ProofBatch0058 ProofBatch0024 ProofBatch0080 ProofBatch0095 ProofBatch0036 ProofBatch0091 ProofBatch0154 ProofBatch0011 ProofBatch0059 ProofBatch0025 ProofBatch0002 ProofBatch0030 ProofBatch0005 ProofBatch0010 ProofBatch0009 ProofBatch0027 ProofBatch0004 ProofBatch0028 ProofBatch0006 ProofBatch0008 ProofBatch0042 ProofBatch0019 ProofBatch0029 ProofBatch0120 ProofBatch0017 ProofBatch0125 ProofBatch0078 ProofBatch0076 ProofBatch0051 ProofBatch0047 ProofBatch0040 ProofBatch0020 ProofBatch0074 ProofBatch0139 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0126 ProofBatch0085 ProofBatch0075 ProofBatch0134 ProofBatch0068 ProofBatch0070 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0052 ProofBatch0073 ProofBatch0140 ProofBatch0118 ProofBatch0142 ProofBatch0087 ProofBatch0132 ProofBatch0130 ProofBatch0127 ProofBatch0144 ProofBatch0148 ProofBatch0146 ProofBatch0150 ProofBatch0151 ProofBatch0081 ProofBatch0090 ProofBatch0113 ProofBatch0111 ProofBatch0106 ProofBatch0055 ProofBatch0077 ProofBatch0049 ProofBatch0072 ProofBatch0117 ProofBatch0088 ProofBatch0057 ProofBatch0038 ProofBatch0032 ProofBatch0050 ProofBatch0093 ProofBatch0064 ProofBatch0079 ProofBatch0105 ProofBatch0103 ProofBatch0104 ProofBatch0112 ProofBatch0131 ProofBatch0089 ProofBatch0071 ProofBatch0082 ProofBatch0083 ProofBatch0015 ProofBatch0124 ProofBatch0141 ProofBatch0096 ProofBatch0102 ProofBatch0098 ProofBatch0092 ProofBatch0097 ProofBatch0116 ProofBatch0133 ProofBatch0135 ProofBatch0123 ProofBatch0099 ProofBatch0084 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0121 ProofBatch0031 ProofBatch0033 ProofBatch0122 ProofBatch0128 ProofBatch0136 ProofBatch0094 ProofBatch0147 ProofBatch0145 ProofBatch0149 ProofBatch0153.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission.
From Stdlib Require Lia ZArith Relations List.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.

Module QdLj.
Import QarF QPW QBK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Open Scope N_scope.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai Qaa QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5.

Local Opaque Yc9g baselineSubmission YVt.
Import Qxv Qro QAC QOR QjQ Qagv.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaF QaL QJ Qaf Qaa Qbe Qcm Qa4 QbH Qcx QbC Qix QkB Qai QbI QaM QEX Qro QgC Qw6 QlB Qpj.
Open Scope N_scope.
Open Scope N_scope.
Import Qa4 QaF Qcx Qix Qap QbB Qce QaY Qpj QlB QcIA QwL Qcy QeM QJm QeO.




Import QZL QXw QsB Qaei Qaer Qao Qa2 QU Qac Qaem Qaeu Qaev QBy Qaex Qaez.


Import Qaeq QafH QafL.


Import QahR Qq3 QGh QiW QnV QBK QaJS.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai Qaa QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5.

Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk QafG QmB Qaee Qaef Qaey.
 
Theorem YkXo:covered_starts(fun _ _ s0 k=>YbFk QG.entry_call(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr YkOC)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydz5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRi(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdSX input ctxt s0 k D Sites(YdSf input ctxt s0 k D)Entries P)as Measured.
exact(YdQ9 start M(YdRf start M B Sites)
(YdQB QG.entry_call start M Measured)).
Qed.
End QdLj.

Module QFB.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Open Scope N_scope.
 
 
Definition over(l:list(mlstring*N))f:=match sharp_listed l f with Some n=>Some n|None=>YkVE f end.
Definition Y2C l:=covered_starts(fun _ _ s0 k=>YiY QG.entry_call(set_clock k s0) (over l)).
Lemma YkXp:Y2C[].
Proof. refine(YbZ _ _ _ Yhr);intros input ctxt s0 k _ f args p sh n D Q;apply Yfi;exact(YkVH _ _ _ _ _ _ D Q). Qed.
Lemma YNg l f args p sh n:Y2C l ->FLOOKUP Yi f=Some(args,(p,sh)) ->YjF p n ->Y2C((f,n)::l).
Proof.
intros E D B;refine(YbZ _ _ _(YaA _ _ E B));intros input ctxt s0 k(Env&Bu)g args' q sh' m D' Q.
unfold over in Q;cbn[sharp_listed]in Q;destruct(bool_decide(g=f))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;injection Q as<-;exact Bu.
- exact(Env _ _ _ _ _ D' Q).
Qed.
Lemma YkXq l p n:Y2C l ->Ymv(over l)2 p=Some n ->YjF p n.
Proof. intros E Q;refine(YbZ _ _ _ E);intros input ctxt s0 k Env;exact(YWv _ _ _ 2 Env p n Q). Qed.
Lemma covered_step l f args p sh n:Y2C l ->FLOOKUP Yi f=Some(args,(p,sh)) ->Ymv(over l)2 p=Some n ->Y2C((f,n)::l).
Proof. intros E D Q;exact(YNg l f args p sh n E D(YkXq l p n E Q)). Qed.

 
Definition finish_price:N:=237429633800409.
Definition walk_row:N:=237651256625762.
Definition walk_table:=List.fold_left(fun(m:Yox)(a:mlstring*N)=>m|+a)sharp_rows FEMPTY.
Lemma YkXr F:forall l(m:Yox),(forall f n,List.In(f,n)l ->forall args p sh,FLOOKUP Yi f=Some(args,(p,sh)) ->@Ycm F YI p n) ->
@Yds F(YaX m) ->@Yds F(YaX(List.fold_left(fun(m:Yox)(a:mlstring*N)=>m|+a)l m)).
Proof.
induction l as[|[g n]r IH];intros m H E;[exact E|];cbn[List.fold_left];apply IH;[intros f k I;exact(H f k(or_intror I))|].
intros f args p sh k D Q;unfold YaX in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide(g=f))as[<-|_].
- injection Q as<-;exact(H g n(or_introl eq_refl)_ _ _ D).
- exact(E _ _ _ _ _ D Q).
Qed.
Lemma YkXs F f n:List.In(f,n)sharp_rows ->forall args p sh,FLOOKUP Yi f=Some(args,(p,sh)) ->@Ycm F YI p n.
Proof.
intros Q args p sh D;pose proof(proj1(List.forallb_forall _ _)YkVF _ Q)as C;cbn[fst snd]in C.
destruct(YaX sharp_table f)as[m|]eqn:L;[|discriminate C];apply N.eqb_eq in C;subst m;exact(YkVD F _ _ _ _ _ D L).
Qed.
Lemma YkXt F:@Yds F(YaX walk_table).
Proof.
apply YkXr;[|intros f args p sh n D Q;exact(YaK2 _ _ _ _ _ D Q)].
intros f n I args p sh D;exact(YkXs F f n I args p sh D).
Qed.
Lemma walk_checked:cell_body walk_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(walk_table|+ (strlit "_node_rlp_finish",finish_price))Ykp=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque walk_table sharp_rows.
Lemma finish_decl:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem walk_row_work F:@Ycm F YI Ykp walk_row.
Proof.
destruct walk_checked as(A&B);refine(YkXn F _ _ _ _ B).
exact(YmM _ _ _ _ _ _(YkXt F)finish_decl(YkXn F _ _ _(YkXt F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbFg.
Theorem sharp_walk_work {F} root(start:state 64 F):YbFk root start ->Yb2 root start(While Ykk Ykp)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Ykk Ykp)st/\mapped st/\
((~Yb0M Ykk st/\j=0) \/exists ptr chain,YmR st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames);
[|unfold fill_loop_price;pose proof(YbFh _ _ _ Layout);nia].
eapply(Ynt YI Ykk Ykp inv walk_row);
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0M Ykk st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbFh _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1F Ykp eq_refl F _ _ Body).
- assert(Next:reached root start(While Ykk Ykp)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YQ _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0M Ykk u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFj;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=123867876038894569015.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbFg.
Theorem fill_covered:YjF(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(YbZ _ _ _(YaA _ _ YkXp YkXo));intros input ctxt s0 k(Env&Size).
refine(YWx _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
Theorem deletion_covered:YjF(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YkVe)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with YkW8;exact(YkW9 start M B Descent).
Qed.
Local Transparent over walk_row YbFg.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",fill_price)].
Definition set_price:N:=5950238250006360387404.
Definition root_price:N:=123867887013455658261.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",123867887013455658261);(strlit "mpt_set",5950238250006360387404);(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",5950238237352131570466)].
Fixpoint layered(l m:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>andb(match FLOOKUP Yi f with None=>false
|Some(_,(p,_))=>match Ymv(over(r++m))2 p with Some k=>k=?n|None=>false end end)(layered r m)end.
Lemma YkXu m:Y2C m ->forall l,layered l m=true ->Y2C(l++m).
Proof.
intro E;induction l as[|[f n]r IH];intro Q;[exact E|];cbn[layered]in Q;apply andb_true_iff in Q as[H Q].
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate H].
destruct(Ymv _ _ _)as[k|]eqn:C;[|discriminate H];apply N.eqb_eq in H;subst k.
exact(covered_step _ f args p sh n(IH Q)D C).
Qed.
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y2C trie_layers.
Proof.
refine(YNg _ _ _ _ _ _ _ Yb1Y insert_covered).
refine(YNg _ _ _ _ _ _ _ Yb1Z deletion_covered).
exact(YNg _ _ _ _ _ _ YkXp Yb1a fill_covered).
Qed.
Theorem trie_env_covered:Y2C(trie_tops++trie_layers).
Proof. exact(YkXu _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:YjF YkSj set_price.
Proof. refine(YbZ _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1b(proj1 tops_named)). Qed.
Theorem sharp_root:YjF YkSk root_price.
Proof. refine(YbZ _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1c(proj2 tops_named)). Qed.
End QFB.

Module QdLk.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAp QdLJ Qzh QdLK.
 
Definition chain(a:word 64)w i:Prop:=i=0 \/(YPc<=w2n a/\w2n a+w*(i-1)<YcP).
Lemma YkXv a w i:0<w ->chain a w i ->YPc<=w2n(a+n2w(w*i))%w/\w2n(a+n2w(w*i))%w<YcP ->w*(i+1)<2^63 ->chain a w(i+1).
Proof.
intros W C H S;right;destruct C as[->|[L U]].
- replace(w*0)with 0 in H by lia;rewrite(proj1 WORD_ADD_0)in H;lia.
- assert(E:w2n(a+n2w(w*i))%w=w2n a+w*i).
{ assert(D:i=0 \/1<=i)by lia;destruct D as[->|D];[replace(w*0)with 0 by lia;rewrite(proj1 WORD_ADD_0);lia|].
rewrite(sum_value a(n2w(w*i)));rewrite small_word by(unfold wrap;lia);[reflexivity|].
unfold wrap,YcP in*;nia. }
rewrite E in H;lia.
Qed.
Lemma YkXw a w i:0<w ->chain a w i ->w*i<=Yi7+w.
Proof. intros W[->|[L U]];unfold YPc,YcP,Yi7 in*;nia. Qed.
Lemma cell_place a:ordinaryDomain a ->YPc<=w2n a/\w2n a<YcP.
Proof. intro H;apply YkPK in H;lia. Qed.
Lemma both_ok F f n P Q:@spec_ok F f(priced n P) ->@spec_ok F f(returns Q) ->@spec_ok F f(priced n(fun vs v=>P vs v/\Q vs v)).
Proof.
intros A B ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof(A ps body sh D s w vs(fun j=>j<=n vs)(fun v _ j=>j<=n vs/\P vs v)M W L Sh(conj(fun j H=>H) (fun v w' j H H'=>conj H H'))r t k E Nt K)as X.
pose proof(B ps body sh D s w vs(fun _=>True)(fun v _ _=>Q vs v)M W L Sh(conj(fun j=>I) (fun v w' j H=>H))r t k E Nt K)as Y.
destruct r as[[]|];try exact(Hx k X).
destruct X as(w1&W1&X1&X2),Y as(w2&W2&Y1);exists w1;split;[exact W1|exact(Hr _ _ _ X1(conj X2 Y1))].
Qed.
Definition YkXx(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[_;panSem.Val(Word s);panSem.Val(Word n)]=>n<>n2w 1 ->inside s(w2n n)|_=>True end.
Lemma YkXy F:@spec_ok F(strlit "rlp_encode_bytes") (returns YkXx).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_);(strlit "memcpy",_)]10);[tables;[exact(YkRr F)|exact(YkPi F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_bytes;walk;try apply Hx.
all:apply Hr;unfold YkXx.

all:try match goal with C:YkPg _ _|- _=>intros _;exact C end.
all:use_equal;intro N;exfalso;exact(N eq_refl).
Qed.
Theorem YkXz F:@spec_ok F(strlit "rlp_encode_bytes") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsC(w2n n)|_=>0 end) (fun vs v=>YOQ vs v/\YkXx vs v)).
Proof. exact(both_ok F _ _ _ _(YkRx F) (YkXy F)). Qed.
Import QEA QFB.
Local Transparent Yi guestAst.
Lemma YkY0:YlI(strlit "access_list_payload_len") (YkV8(strlit "access_list_payload_len")) (Yh guestFn_access_list_payload_len)One/\
YlI(strlit "auth_list_payload_len") (YkV8(strlit "auth_list_payload_len")) (Yh guestFn_auth_list_payload_len)One/\
YlI(strlit "auth_payload_len") (YkV8(strlit "auth_payload_len")) (Yh guestFn_auth_payload_len)One/\
YlI(strlit "tx_put_u256") (YkV8(strlit "tx_put_u256")) (Yh guestFn_tx_put_u256)One/\
YlI(strlit "rlp_encode_word") (YkV8(strlit "rlp_encode_word")) (Yh guestFn_rlp_encode_word)One/\
YlI(strlit "rlp_list_header_len") (YkV8(strlit "rlp_list_header_len")) (Yh guestFn_rlp_list_header_len)One/\
YlI(strlit "rlp_encode_list_header") (YkV8(strlit "rlp_encode_list_header")) (Yh guestFn_rlp_encode_list_header)One.
Proof. unfold YlI;vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma YkY1 F:@Ycm F YI(Yh guestFn_tx_put_u256)13100.
Proof.
refine(YkSa[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _[strlit "dst";strlit "v"]_ _ _);[tables;[exact(YkS0 F)|exact(Y0w F)|exact(YkS6 F)|exact(YkRx F)|exact(YkS1 F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L.
destruct dst as[[?]|?|? ?];unfold guestFn_tx_put_u256;walk.
all:try closes.
Qed.
Definition YkY2:N:=10^23.


Definition YkY3:specs:=[(strlit "access_list_payload_len",Ygo YkY2);(strlit "auth_list_payload_len",Ygo YkY2);(strlit "auth_payload_len",Ygo 2000);
(strlit "tx_put_u256",Ygo 13100);(strlit "rlp_encode_word",Ygo 390);(strlit "rlp_list_header_len",Ygo 200);(strlit "rlp_encode_list_header",Ygo 390);
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsC(w2n n)|_=>0 end) (fun vs v=>YOQ vs v/\YkXx vs v))].
Lemma row_spec F f args p sh n:FLOOKUP Yi f=Some(args,(p,sh)) ->(match YkVE f with Some m=>m<=?n|None=>false end)=true ->@spec_ok F f(Ygo n).
Proof.
intros D Q;destruct(YkVE f)as[m|]eqn:L;[|discriminate Q];apply N.leb_le in Q.
refine(Yy1 F f args p sh n D _);intros s r t k M E Nt K;eapply N.le_trans;[exact(YkVH F f args p sh m D L s r t k M E Nt K)|exact Q].
Qed.
Lemma YkY4 F:@specs_ok F YkY3.
Proof.
destruct YkY0 as(D1&D2&D3&D4&D5&D6&D7).
unfold YkY3.
apply specs_cons;[refine(row_spec F _ _ _ _ _ D1 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D2 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(Yy1 F _ _ _ _ _ D4(YkY1 F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YkXz F)|apply specs_nil].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;
unfold after,YsC,Yi7 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
 
Ltac stuck Hx:=match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[apply Hx;nums|split;intro;walk;apply Hx;nums]]end.
Lemma YkY5 b w i q:0<w ->w<2^20 ->chain b w i ->q=(b+n2w i*n2w w)%w ->YPc<=w2n q/\w2n q<YcP ->chain b w(i+1).
Proof.
intros W S C ->P;pose proof(YkXw b w i W C)as Top;unfold Yi7 in Top.
rewrite word_mul_n2w in P;replace(i*w)with(w*i)in P by lia;apply(YkXv b w i W C P);change(2^63)with 9223372036854775808;change(2^20)with 1048576 in S;lia.
Qed.
Lemma YkY6 s n:inside s n ->n<>0 ->YPc<=w2n s/\w2n s<YcP.
Proof. unfold inside;lia. Qed.
Definition YkY7:N:=10^15.
Theorem YkY8 F:@Ycm F YI(Yh guestFn_tx_put_blob_hashes)YkY7.
Proof.
refine(YkSa YkY3 30 _[strlit "dst";strlit "buf";strlit "n"]_(YkY4 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkY7 in Hx;change(10^15)with 1000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_blob_hashes,YkY3;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "dst",ValWord d);(strlit "buf",ValWord b);(strlit "n",ValWord n)] /\chain b 32 i/\a<=2000+3000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|unfold after;lia]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkXw b 32 i eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with S:_/\YkXx _ _|- _=>destruct S as[_ S];unfold YkXx in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
refine(YkY5 b 32 i _ eq_refl eq_refl Ch eq_refl _);match goal with S:inside _ _|- _=>refine(YkY6 _ _ S _)end;vm_compute;discriminate. }
all:stuck Hx.
Qed.

Lemma YkY9(a b c:word 64):(a+b+c)%w=(a+c+b)%w.
Proof. rewrite<-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition YkYA:N:=10^24.
Theorem YkYB F:@Ycm F YI(Yh guestFn_tx_put_authorizations)YkYA.
Proof.
refine(YkSa YkY3 30 _[strlit "dst";strlit "recs";strlit "n"]_(YkY4 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkYA in Hx;change(10^24)with 1000000000000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,YkY3,YkY2;change(10^23)with 100000000000000000000000;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i/\a<=100000000000000000010000+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkXw(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w|- _=>exact(YkY5 _ 120 i _ eq_refl eq_refl Ch(YkY9 _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition YkYC:N:=10^24.
Theorem YkYD F:@Ycm F YI(Yh guestFn_tx_put_access_list)YkYC.
Proof.
refine(YkSa YkY3 60 _[strlit "dst";strlit "recs";strlit "n"]_(YkY4 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkYC in Hx;change(10^24)with 1000000000000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,YkY3,YkY2;change(10^23)with 100000000000000000000000;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=100000000000000000010000+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkXw(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with|- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>
assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;
apply(Yfk(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j/\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];
intros l u' e(j&p' &q' & -> &Ch' &Co');pose proof(YkXw keys 32 j eq_refl Ch')as Top';unfold Yi7 in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_/\YkXx[_;_;panSem.Val(Word(n2w 32))]_|- _=>destruct S as[_ S];unfold YkXx in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(YkY5 _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _|- _=>refine(YkY6 _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w|- _=>exact(YkY5 _ 24 i _ eq_refl eq_refl Ch(YkY9 _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdLk.

Module QdLl.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAp QdLJ Qzh QdLK QdLk Q9t Q4v QYM.
 
Definition YkYE:prog 64:=While YbwZ YbwR.
Definition YkYF:prog 64:=While(Cmp Less(Var Local(strlit "j")) (Var Local(strlit "ns")))
(Seq(panLang.Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)]];panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 0)]);panLang.Const(n2w 20)])
(Seq(panLang.Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)];Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 8)]);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 32)]];panLang.Const(n2w 32)])
(Seq(panLang.Assign Local(strlit "k") (Op asm.Add[Var Local(strlit "k");panLang.Const(n2w 1)])) (panLang.Assign Local(strlit "j") (Op asm.Add[Var Local(strlit "j");panLang.Const(n2w 1)]))))).
Lemma YkYG:YkYE=YkYF.
Proof. reflexivity. Qed.
Definition YkYH:N:=10^13.
Definition YkYI:specs:=[(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiE(w2n n)|_=>0 end)copied)].
Lemma YkYJ F:@specs_ok F YkYI.
Proof. apply specs_cons;[exact(Y9Q F)|apply specs_nil]. Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;
unfold after,YiE,Yi7 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.

Local Ltac see:=repeat match goal with H:?T|- _=>lazymatch type of T with Prop=>idtac H ":" T;fail|_=>fail end end;match goal with|- ?g=>idtac "GOAL" g end.
Theorem YkYK F:@Ycm F YI YkYE YkYH.
Proof.
refine(Ytw F YkYI 30 _[strlit "j";strlit "ns";strlit "acc2";strlit "al_keys";strlit "k"]_(YkYJ F)_).
intros vs w L;destruct vs as[|j[|ns[|acc[|ak[|k[|? ?]]]]]];try discriminate L;clear L.
unfold YkYH;change(10^13)with 10000000000000.
rewrite YkYG;unfold YkYF,YkYI.
destruct j as[[j]|?|? ?],ns as[[ns]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(Yfk(fun l _ a=>exists m,l=[(strlit "j",ValWord(j+n2w m)%w);(strlit "ns",ValWord ns);(strlit "acc2",acc);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\chain(ak+k*n2w 52)%w 52 m/\a<=2000+3000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkXw _ 52 m eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[cbv beta;nums|split;intro G;walk].
all:cbv beta;try solve[nums].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]].
match goal with S:copied[Val(Word(ak+(k+n2w m)*n2w 52)%w);_;_]_|- _=>cbn[copied]in S;pose proof(YkY6 _ _ S ltac:(vm_compute;discriminate))as P end.
replace(ak+(k+n2w m)*n2w 52)%w with(ak+k*n2w 52+n2w(52*m))%w in P.
2:{ rewrite<-(n2w_w2n ak),<-(n2w_w2n k),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkXv _ 52 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
all:see.
Qed.
End QdLl.

Module QdLm.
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
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD.
 
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint seq_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b
|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&seq_spine b
|Dec _ _ _ b=>seq_spine b|DecCall _ _ f _ b=>allowed f&&seq_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma YkYL {F} p:seq_spine p=true ->forall(s t:state 64 F)goal,
panSem.code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];
pose proof(Yfb _ _ _ _ C Edge)as Cu;
cbn[seq_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Definition YkYM(m:prog 64->bool)(goal:prog 64)(early:prog 64->bool)(anchor:prog 64):Prop:=
(forallb(cut_entry Yvf m(fun _=>true))(functions guestAst)=true/\
Ye7 Yvf m(fun _=>true)QG.entry_call=true/\
Ye7 Yvf m(fun _=>true)goal=false) /\
forallb(YaG m YxL)(functions guestAst)=true/\
seq_spine m YxL Yal=true/\m goal=true/\
first_before early m Yal=Some anchor.
Theorem YkYN {F}(start x:state 64 F)m goal early anchor:YkYM m goal early anchor ->mapped start ->
reached QG.entry_call start goal x ->exists u,reached QG.entry_call start anchor u/\caller_path m goal x anchor u.
Proof.
intros((Closed&Root&Bad) &Ex&Check&Hit&First)M Site.
destruct array_route as(_&_&_&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(YkYL _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path Hit)as Way.
destruct(Ywy _ _ _ _ _ _ _ Way First)as(e&Early&Tail).
exists e;split;[|exact Tail].
eapply Yn;[exact Seen|exact(cut_path_reaches _ _ _ _ _ Early)].
Qed.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,YkYM m goal YCZ Yng ->spine_slot m(strlit "nal")YWU=true ->
m Yng=false ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,YkYM m goal(Yfe "al_keys")YuR ->spine_slot m(strlit "nkeys")YuR=true ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=YkOq).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YkOo))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yng u ->Yo u array ->YhoM u array).
{ intros u array Ru Hp;apply(YkOp 2 start u array);refine(Rows0(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkYN start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&_&Fit).
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&_).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yng in P0.
inversion P0;subst;[exfalso;unfold Yng in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YWU _|-_=>
assert(Edge:child_run Yng u YWU(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))
by(unfold Yng;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwj u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yz)with 2952790016 in Lim;unfold address_limit;lia.
- intros m goal x Route Slot R;destruct(YkYN start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeF _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=YkOq).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YemI u t array Cu H Fit Nal Way)|unfold YkOq;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(YemM u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split;[|exact Lc].
unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path Slot);exact Kc.
Qed.
 
Definition YkYO(i:mlstring) (n:exp 64 ->bool) (p:prog 64):bool:=match p with While(Cmp Less(Var Local j)e)b=>bool_decide(j=i) &&n e|_=>false end.
Definition is_local(x:mlstring) (e:exp 64):bool:=match e with Var Local y=>bool_decide(x=y)|_=>false end.
Definition YkYP(x:mlstring) (e:exp 64):bool:=match e with Op asm.Add[Var Local y;panLang.Const _]=>bool_decide(x=y)|_=>false end.
Definition heads(m:prog 64->bool) (p:prog 64):bool:=match p with Seq a _=>m a|_=>false end.
Definition YkYQ(m:prog 64->bool) (p:prog 64):bool:=match p with Seq(Assign Local _(panLang.Const _))b=>m b|_=>false end.
Definition YkYR(m:prog 64->bool)i loop rest:Prop:=
(forallb(YqF m Ymj)(functions guestAst)=true/\YeZ(YiZ m)QG.entry_call=[Seq loop rest;loop]) /\
YpH(heads m) (Seq(Assign Local i(panLang.Const(n2w 0))) (Seq loop rest)) /\m loop=true.
Lemma YkYS {F} m(u s:state 64 F)p q:forallb(YqF m Ymj)(functions guestAst)=true ->panSem.code u=Yi ->
child_run p u q s ->m q=true ->YiZ m p=true.
Proof.
intros D C Edge Hit;destruct Edge;cbn[YiZ];rewrite ?Hit,?orb_true_r;try reflexivity.
- destruct(negb _);rewrite Hit,?orb_true_r;reflexivity.
- pose proof(Yb2W m Ymj D _ _ _ _ _ _ C H Hit)as Bad;discriminate Bad.
- pose proof(Yb2W m Ymj D _ _ _ _ _ _ C H Hit)as Bad;discriminate Bad.
Qed.
Theorem loop_entry {F} m i g b rest(start u s:state 64 F)q:YkYR m i(While g b)rest ->panSem.code start=Yi ->
reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->
Ya s i(n2w 0) /\exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x.
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(YkYS m u s q _ D(YP _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc5 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(Yki _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[apply YaS|exists x;split;[exact Rx|reflexivity]].
Qed.
 
Definition YkYT(m:prog 64->bool):prog 64:=match YeZ m QG.entry_call with[p]=>p|_=>panLang.Skip end.
Definition warm_mark:=YkYO(strlit "i") (YkYP(strlit "nal")).
Definition YkYU:=YkYO(strlit "i") (is_local(strlit "nkeys")).
Definition copy_mark(p:prog 64):bool:=match p with While _(Dec x _ _ _)=>bool_decide(x=strlit "acc2")|_=>false end.
Definition body_of(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition YkYV(m:prog 64->bool):prog 64:=match YeZ(YiZ m)QG.entry_call with Seq _ r::_=>r|_=>panLang.Skip end.
Definition YkYW:exp 64:=Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)].
Definition YkYX:exp 64:=Var Local(strlit "nal").
Definition YkYY:exp 64:=Var Local(strlit "nkeys").
Definition warm_body:=body_of(YkYT warm_mark).
Definition YkYZ:=body_of(YkYT YkYU).
Definition warm_loop:=While(below(strlit "i")YkYW)warm_body.
Definition YkYa:=While(below(strlit "i")YkYY)YkYZ.
Definition copy_loop:=While(below(strlit "i")YkYX)YXu.
Definition Y63 m(loop:prog 64):=Seq(Assign Local(strlit "i") (panLang.Const(n2w 0))) (Seq loop(YkYV m)).
Definition entry_mark m:=YkYQ(heads m).
Lemma YkYb:YkYR warm_mark(strlit "i")warm_loop(YkYV warm_mark).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYc:YkYR YkYU(strlit "i")YkYa(YkYV YkYU).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYd:YkYR copy_mark(strlit "i")copy_loop(YkYV copy_mark).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYe:YkYM(entry_mark warm_mark) (Y63 warm_mark warm_loop)YCZ Yng/\
spine_slot(entry_mark warm_mark) (strlit "nal")YWU=true/\entry_mark warm_mark Yng=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYf:YkYM(entry_mark copy_mark) (Y63 copy_mark copy_loop)YCZ Yng/\
spine_slot(entry_mark copy_mark) (strlit "nal")YWU=true/\entry_mark copy_mark Yng=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYg:YkYM(entry_mark YkYU) (Y63 YkYU YkYa) (Yfe "al_keys")YuR/\
spine_slot(entry_mark YkYU) (strlit "nkeys")YuR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma loop_shapes:framed(strlit "nal")warm_body=true/\framed(strlit "nal")YXu=true/\framed(strlit "nkeys")YkYZ=true/\
framed_stride(strlit "i")warm_body=Some 1/\framed_stride(strlit "i")YXu=Some 1/\framed_stride(strlit "i")YkYZ=Some 1 .
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma Ycdm {F} x b(st u:state 64 F)r pos:framed x b=true ->(r=None \/r=Some Continue) ->
eval st(Var Local x)=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u(Var Local x)=Some(ValWord pos).
Proof.
intros Fr Way E Run;cbn[eval]in*;pose proof(Ybk x b Fr(dec_clock st)u r Run ltac:(destruct Way as[->| ->];exact I))as K.
rewrite K;exact E.
Qed.
Lemma YkYh {F} (s:state 64 F)i x v w:x<>i ->Ya s x w ->eval(set_var i v s) (Var Local x)=Some(ValWord w).
Proof. intros N H;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Lemma YkYi:framed_stride(strlit "i")warm_body=Some 1.
Proof. apply loop_shapes. Qed.
Lemma YkYj:framed_stride(strlit "i")YXu=Some 1.
Proof. apply loop_shapes. Qed.
Lemma YkYk:framed_stride(strlit "i")YkYZ=Some 1.
Proof. apply loop_shapes. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYb(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYd(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkYa s ->q<>YkYa ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 YkYU YkYa)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYc(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y63 warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYe as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y63 copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYf as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y63 YkYU YkYa)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=YkOq.
Proof. destruct YkYg as(A&B);exact(proj2 Counts _ _ x A B). Qed.
Theorem warm_loop_work row:Yb2 QG.entry_call start warm_body row ->
Yb2 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkYW)warm_body row(address_limit+1)).
Proof.
apply YkOt;[discriminate|exact(YkYi)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkYW in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdm(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkYW;cbn[eval OPT_MMAP];pose proof(YkYh x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq in*;lia].
Qed.
Theorem copy_loop_work row:Yb2 QG.entry_call start YXu row ->
Yb2 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkYX)YXu row address_limit).
Proof.
apply YkOt;[discriminate|exact(YkYj)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nal")YXu st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYh x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq in*;lia].
Qed.
Theorem slots_loop_work row:Yb2 QG.entry_call start YkYZ row ->
Yb2 QG.entry_call start YkYa(scan_cost(below(strlit "i")YkYY)YkYZ row YkOq).
Proof.
apply YkOt;[discriminate|exact(YkYk)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nkeys")YkYZ st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYh x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq in*;lia].
Qed.
End Loops.
End QdLm.

Module QdLn.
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
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QdL7 QdLl Q4v QvA QaP Qbl QdL8 QaT Qck QsD QdLm QnM QU.

 
Definition eighteen:exp 64:=panLang.Const(n2w 18).
Definition is_18(e:exp 64):bool:=match e with panLang.Const w=>w2n w=?18|_=>false end.
Definition YkYl:=YkYO(strlit "i")is_18.
Definition YkYm:=body_of(YkYT YkYl).
Definition fixed_loop:=While(below(strlit "i")eighteen)YkYm.
Definition YkYn:=YkYO(strlit "i") (is_local(strlit "dcap")).
Definition YkYo:exp 64:=Var Local(strlit "dcap").
Definition deletion_row:=body_of(YkYT YkYn).
Definition YkYp:prog 64:=Q7Z.scan_body.
Definition YkYq:=While(below(strlit "i")YkYo)deletion_row.
Definition set_i:prog 64:=Assign Local(strlit "i") (panLang.Const(n2w 0)).
Definition YkYr:=Seq set_i YkYq.
Lemma deletion_shape:YkYp=Dec(strlit "dcap")One(panLang.Load One(increment(strlit "del") (n2w 24)))YkYr.
Proof. vm_compute;reflexivity. Qed.
Lemma YkYs:YkYR YkYl(strlit "i")fixed_loop(YkYV YkYl).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YkYt(p:prog 64):bool:=match p with Seq _ b=>YkYn b|_=>false end.
Lemma YkYu:(forallb(YqF YkYn Ymj)(functions guestAst)=true/\YeZ(YiZ YkYn)QG.entry_call=[YkYr;YkYq]) /\
YpH YkYt YkYp/\YkYn YkYq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYv:framed_stride(strlit "i")YkYm=Some 1/\framed_stride(strlit "i")deletion_row=Some 1/\framed(strlit "dcap")deletion_row=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem YkYw row:Yb2 QG.entry_call start YkYm row ->
Yb2 QG.entry_call start fixed_loop(scan_cost(below(strlit "i")eighteen)YkYm row 18).
Proof.
apply YkOt;[discriminate|exact(proj1 YkYv)|vm_compute;reflexivity|intros st u pos r _ E _;exact E|].
intros q u s R E No.
destruct(loop_entry YkYl(strlit "i")_ _ _ start u s q YkYs(proj1 M)R E No ltac:(vm_compute;discriminate))as(Z&_).
split;[exact Z|exists(n2w 18);split;[reflexivity|vm_compute;discriminate]].
Qed.
Definition YkYx cap:Prop:=forall u,reached QG.entry_call start YkYp u ->mapped u ->Ye7n u(strlit "del")cap.
Theorem YkYy cap row:cap<2^63 ->YkYx cap ->Yb2 QG.entry_call start deletion_row row ->
Yb2 QG.entry_call start YkYq(scan_cost(below(strlit "i")YkYo)deletion_row row cap).
Proof.
intros Small Count;destruct YkYv as(_&St&Fr).
apply YkOt;[discriminate|exact St|exact Small| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "dcap")deletion_row st u r pos Fr Way E Run).
- intros q u s R E No;destruct YkYu as((D&Only) &Par&Hit).
pose proof(YkYS YkYn u s q _ D(YP _ _(proj1 M)_ _ R)E Hit)as Mk.
pose proof(Yc5 _ _ _ _ _(proj1 M)R Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|exfalso;exact(No eq_refl)].
destruct(Yki _ _ _ _ _ Par(proj1 M)R Hit)as(x&Rx&Step).
rewrite deletion_shape in Step;inversion Step as[? ? ? ? ? v V Sh| | | | | | | | |];subst.
destruct(Count x Rx(path_mapped _ _ _ _ M Rx))as(tab&pos&Tab&Slot&Le).
pose proof(YOJ _ _ _ _ _ Tab Slot V)as ->.
unfold YkYr in E;inversion E as[| |? ? ? w Run| | | | | | |];subst.
unfold set_i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[apply YaS|exists pos;split;[|exact Le]].
unfold YkYo;apply YkYh;[discriminate|apply YaS].
Qed.
End Loops.
End QdLn.

Module QdLo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmY QIU Qau Qan Qaj Qbk Qcb QQ QahC Qai Qcz QTB Qaf QJ Qyb QaS Qaa QN QG QcU Qad QaXD Qam Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YkYz {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start Yal u ->Y8 u.
Proof.
intros M B Standalone Pairs Time Site.
refine(YkR YcqV start u Yal lower tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdLo.

Module QGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qc2 QT QN QQ Qat QaE QbS QbW QbK QcV QkJ QBB Qa5h Qav Qa5c Qa5Z Qa5f Q5z Qa5i QGl QWk Q4R QWW QjN Qiq QfM QjX QJ Qaa Qax QG QcP Qai Qcz Qde Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition YkZ0:=22707441533474650056188727544442778249766271068299790502938319450375478466438425106002181705047910.
Example free_builder_checked:Ymv Y9O 2(Yh guestFn_update_builder_from_tx)=Some YkZ0.
Proof. vm_compute;reflexivity. Qed.
Definition YkZ1:=6+YkZ0+Yatt.
Example free_merge_checked:Ymv(YbqP YkZ0 Yatt)0 YhM=Some YkZ1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ymv Y9O YkZ0 Yatt Yasc builder_table Yasq.
Lemma YkZ2 {F}:YaN2(@Yatg F)Y9O.
Proof.
intros f ps p sh h D P s r t k A M;exact(Qa3I.YafF _ _ _
(Yatb _ _(@Yasd F) (@YatL F)) (@Yasr F)f h P ps p sh D s M A r t k).
Qed.
Theorem YkZ3 {F}:@Y3m F(Yh guestFn_update_builder_from_tx)YkZ0.
Proof.
exact(Yati YS8 Yatk Y9O 2 YkZ2
_ _(f_equal fst incorporation_arena_checks)free_builder_checked).
Qed.
 
Lemma merge_env {F} (valid:prog 64 ->state 64 F ->Prop)b:
YDx valid(Yh guestFn_update_builder_from_tx)b ->
YaN2 valid(YbqP b Yatt).
Proof.
intros B f ps p sh n L Q;unfold YbqP in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;intros s r t k _ M;exact(@Yatv F s r t k M).
Qed.
Theorem YkZ4 {F}:@Y3m F YhM YkZ1.
Proof.
refine(Yati YS8 Yatk _ 0(merge_env Yatg _ _)_ _(f_equal snd incorporation_arena_checks)free_merge_checked).
intros s r t k A M;exact(YkZ3 s M A r t k).
Qed.

 
Definition merge_entry(p:prog 64):bool:=match p with Seq a _=>Yb5y(strlit "update_builder_from_tx")a|_=>false end.
Example merge_entry_scope:
forallb(YaG merge_entry YlV)(functions guestAst)=true/\forallb(YaG merge_entry Yje)(functions guestAst)=true/\
excludes_site merge_entry Yje YfX=true/\merge_entry YhM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkZ5 {F}(start u:state 64 F)lower:
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YhM u ->lower<=clock u ->Y8 u.
Proof.
intros M B U P;destruct merge_entry_scope as(A1&A2&A3&A4).
refine(YkR merge_entry start u YhM lower A1 A2 _ _ A3 _ _ M B U P A4).
- reflexivity.
- reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YkZ6 {F}(start:state 64 F):
mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb2 QG.entry_call start YhM YkZ1.
Proof.
intros M B U P s r t k At Ms;exact(YkZ4 s Ms(YkZ5 start s 0 M B U P At(N.le_0_l _))r t k).
Qed.
End QGj.

Module QE1.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja Qij QeM QeO Qlh Qo8 Qoq QGj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Definition YkZ7(p:prices) (m i t:N):prices:=
replaced(replaced(replaced(replaced p Transactions(window_rows t))SystemCall(Yanu m i))Requests(Yanw m i))Withdrawals(Yarm+i).



Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Theorem YkZ8:YjF YhM YkZ1.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts.
destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
exact(YkZ6(set_clock k s0)M B U P).
Qed.






End Facts.
End QE1.

Module QGZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ Qat QaE Qc7 QbS QbW Qnn QbK QcV QkJ QBB Qa5h Qav Qa5c Qa5Z Qa5f Q5z Qa5i QGl QWk Q4R QWW QjN QaN QU QaZ QaH Qa5b Qa5g QnM Qvx QhV QGz QI5 QJ Qaa QuO QGj.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition YkZ9 {F} root(start:state 64 F)limit:=count_at_site root start Ys2(strlit "outer")limit.
Definition YkZA:=Eval vm_compute in match Ymv Y9O 1 YCX with Some n=>n|None=>0 end.
Example mapped_outer_row_checked:Ymv Y9O 1 YCX=Some YkZA.
Proof. vm_compute;reflexivity. Qed.
Definition YkZB limit:=1+(YI Ye80+
(1+(YI Ye81+(1+(Ye7w YkZA limit YCX+YI Ye7y))))).
Definition YkZC(n:N) (p:prog 64):option N:=match p with Seq(Assign Local key _)_=>if decide(key=strlit "cap")then Some n else None|_=>None end.
Definition YkZD:=counted_loop_extra Y9O 2.
Definition YkZE limit:=
region_quote(YkZC(YkZB limit))YkZD Y9O(Yh guestFn_update_builder_from_tx).
Definition YkZF:=Eval vm_compute in match YkZE 4194304 with Some n=>n|None=>0 end.
Example outer_builder_checked:YkZE 4194304=Some YkZF.
Proof. vm_compute;reflexivity. Qed.
Example one_region n:marked_regions(YkZC n) (Yh guestFn_update_builder_from_tx)=[(Ys2,n)].
Proof. reflexivity. Qed.
Definition YkZG:=6+YkZF+Yatt.
Example outer_merge_checked:Ymv(YbqP YkZF Yatt)0 YhM=Some YkZG.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ymv region_quote marked_regions Y9O YkZF Yatt YkZA YS8 YCX YkZC counted_loop_extra.

Lemma YkZH {F} root(start:state 64 F):YaN2(YQT root start)Y9O.
Proof. intros f ps p sh n L Q s r t k[_ A]M;exact(YkZ2 f ps p sh n L Q s r t k A M). Qed.
Lemma YkZI {F} root(start:state 64 F):YDx(YQT root start)YCX YkZA.
Proof.
intros s r t k[_ A]M;exact(Yati YS8 Yatk Y9O 1 YkZ2
_ _(f_equal(fun x=>snd(snd x))builder_outer_controls)mapped_outer_row_checked s M A r t k).
Qed.
Lemma YkZJ {F} root(start:state 64 F)limit:
YkZ9 root start limit ->YDx(YQT root start)Ys2(YkZB limit).
Proof.
intros Tables s r t k[R A]M;destruct(Tables _ R M A)as(tab&pos&Outer&Slot&Count).
rewrite prep_shape in R|-*;unfold YkZB;apply Yc2D;intros v V C.
pose proof(YOJ _ _ _ _ _ Outer Slot V)as ->.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ C))as AfterCount.
apply Yc2D;intros z Z J;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ AfterCount(seq_right_run _ _ _ _ J))as BeforeLoop.
apply(@Ye7x F root start _ YCX Ye7y pos YkZA(YI Ye7y)limit).
- exact(f_equal snd builder_outer_controls).
- exact(YkZI root start).
- exact(Ye84 _ _).
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Lemma YkZK callee d g b extra:counted_loop_extra callee d g b=Some extra ->
Ymv callee d(While g b)=Some(YI(While g b)+extra).
Proof. Local Transparent Ymv. intro H;unfold Ymv;cbn[normal_quote_using];rewrite H;reflexivity. Qed.
Local Opaque Ymv.
Theorem YkZL {F} root(start:state 64 F):
YkZ9 root start 4194304 ->YDx(YQT root start) (Yh guestFn_update_builder_from_tx)YkZF.
Proof.
intros Tables;refine(Y5W(YkZC(YkZB 4194304))YkZD Y9O
(YQT root start) (arena_check YS8)_(YkZH root start)_ _ _ _ outer_builder_checked).
- intros a s b u S M[R A]Step;split;[eapply reached_child;eassumption|exact(@Yatf F YS8 _ _ _ _ Yatk S M A Step)].
- apply YUJ;intros p j H;rewrite one_region in H;destruct H as[E|[]];injection E as<- <-;exact(YkZJ root start 4194304 Tables).
- apply Yath;[|exact(f_equal fst incorporation_arena_checks)].
intros g b Safe extra L s r t k[_ A]M;exact(Yati YS8 Yatk Y9O 2 YkZ2
(While g b)_ Safe(YkZK _ _ _ _ _ L)s M A r t k).
Qed.
Theorem YkZM {F} root(start:state 64 F):
YkZ9 root start 4194304 ->YDx(YQT root start)YhM YkZG.
Proof.
intros Tables;refine(@QJ.YaN5 F(YQT root start) (arena_check YS8)_(counted_loop_extra(YbqP YkZF Yatt)0)_(merge_env _ _(YkZL root start Tables))YhM _ _ outer_merge_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Yatf F YS8 _ _ _ _ Yatk S Ms A Step)].
- apply Yath;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaEE _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QGZ.

Module QH1.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN.

Import Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YkZN input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->lower<=clock start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yk0Y start lower.
Proof.
intros D start Meter Runs Bound U P.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
assert(Seeds2:Yb1 start(lower+1+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YzK input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1+1)).
{ refine(Yjmc input ctxt s0 k(lower+1+1)D U2 P2 Seeds2(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Rest)
(Yjah start(lower+1+1)(lower+1+1+1+1)ltac:(lia)Txs) (YiT _ _(YiT _ _ Setters))
(Yn1 start lower(lower+1+1)ltac:(lia)Auth)(proj1 Meter _ U2 P2)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaB start(lower+1+1+1+1+1))
by exact(Yjmb input ctxt s0 k(lower+1)D(YjZd start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKH input ctxt s0 k(lower+1)D U P Seeds
(Yjt6 start _(Yjt7 input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
exact(Yk0Z input ctxt s0 k lower Yk0T Yk0U D U P Seeds Txs Rest Setters Auth(proj1 Meter _ U P)Roots Debits Clears Results Leave
(Yk0W input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)).
Qed.
End QH1.

Module QdLp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakh QaH Qn8 QU QQ Qae QN QT QaZ Qad Qaf QaB Qac Qaw Qal0 Qaks Qamv Qamw Qakz Qaky Qaku Qamt QanE QanF Q4L Qcp Qyw Qaq Qas QaI Qm6 Qab Qaa QG Qao QJ Qa2 Qci Qax.
Open Scope N_scope.
Import QaQ QnM Qa5j Qdj Qfi QlS Qbd Qbb.
Open Scope N_scope.

 


Definition YTV {F} (s:state 64 F) (tab:word 64)limit:=exists pos,Yan s tab 24 pos/\w2n pos<=limit.


Lemma YkZO {F} (s:state 64 F)hp r:mapped s ->Ybe s hp r ->YTV s(Yx r) (YDJ(table_stride r)).
Proof.
intros M(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof(Yatl _ _ _ _ _ _ _ _ _ M Lay)as(_&Count).
exists pos;split;[apply Lay|exact Count].
Qed.
Lemma YkZP {F} (s:state 64 F)key tab limit:YTV s tab limit ->Ya s key tab ->Ye7n s key limit.
Proof. intros(pos&Slot&Le)K;exists tab,pos;exact(conj K(conj Slot Le)). Qed.
Lemma YkZQ {F} (s:state 64 F)tab a b:a<=b ->YTV s tab a ->YTV s tab b.
Proof. intros Le(pos&Slot&C);exists pos;split;[exact Slot|lia]. Qed.
 
Lemma Yg2C {F} (s:state 64 F)hp base spec r:mapped s ->YaR s base spec r ->Ybe s hp r ->
Yan s base(record_offset spec) (Yx r) /\YTV s(Yx r) (YDJ(record_stride spec)).
Proof. intros M(Slot&_&St)Rdy;split;[exact Slot|rewrite<-St;exact(YkZO s hp r M Rdy)]. Qed.
End QdLp.

Module QdLq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section Heads.
Context {F:Type}.
Lemma YUu(s u:state 64 F)f args q:
reached(panLang.Call(Some(None,None))f args)s q u ->
(q=panLang.Call(Some(None,None))f args/\u=s) \/exists b ls rt,QJ.entry_call s f args b ls rt/\reached b(set_locals ls(dec_clock s))q u.
Proof.
intro R;induction R as[|p v q w R IH Step];[left;auto|].
destruct IH as[(-> & ->)|(b&ls&rt&E&Path)].
- inversion Step;subst;right;do 3 eexists;split;[eassumption|apply reached_root].
- right;exists b,ls,rt;split;[exact E|eapply reached_child;eassumption].
Qed.
Lemma YkZR(s u:state 64 F)x sh e p q:
reached(Dec x sh e p)s q u ->(q=Dec x sh e p/\u=s) \/exists val,eval s e=Some val/\child_run(Dec x sh e p)s p(set_var x val s) /\reached p(set_var x val s)q u.
Proof.
intro R;induction R as[|a v q w R IH Step];[left;auto|].
destruct IH as[(-> & ->)|(val&E&Edge&Path)].
- pose proof Step as Edge;inversion Step;subst;right;eexists;split;[eassumption|split;[exact Edge|apply reached_root]].
- right;exists val;split;[exact E|split;[exact Edge|eapply reached_child;eassumption]].
Qed.
Lemma seq_head(s u:state 64 F)a b q:
reached(Seq a b)s q u ->(q=Seq a b/\u=s) \/reached a s q u \/exists t,evaluate(a,s)=(None,t) /\reached b t q u.
Proof.
intro R;induction R as[|p v q w R IH Step];[left;auto|].
destruct IH as[(-> & ->)|[Path|(t&E&Path)]].
- inversion Step;subst;right;[left;apply reached_root|right;eexists;split;[eassumption|apply reached_root]].
- right;left;eapply reached_child;eassumption.
- right;right;exists t;split;[exact E|eapply reached_child;eassumption].
Qed.
Lemma YkZS(s u:state 64 F)k x e q:reached(Assign k x e)s q u ->q=Assign k x e/\u=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
End Heads.

Definition prep_mark(p:prog 64):bool:=match p with
|Seq(Assign Local key(panLang.Load _(Op _(Var Local o::_))))_=>bool_decide(key=strlit "cap") &&bool_decide(o=strlit "outer")|_=>false end.
Definition Yxf(f:mlstring):bool:=
negb(bool_decide(f=strlit "update_builder_from_tx")) &&negb(bool_decide(f=strlit "incorporate_tx_into_block")) &&
negb(bool_decide(f=strlit "process_unchecked_system_transaction")) &&negb(bool_decide(f=strlit "process_withdrawals")) &&YxL f.
Definition merge_mark:prog 64->bool:=Yb5y(strlit "incorporate_tx_into_block").
Example prep_scope:
forallb(YaG prep_mark Yxf)(functions guestAst)=true/\
excludes_site prep_mark Yxf YdC=true/\
excludes_site prep_mark Yxf(Seq Ye81 Ye82)=true/\
True.
Proof. split;[|split;[|split;[|exact Logic.I]]];vm_compute;reflexivity. Qed.
Example merge_cut:
forallb(cut_entry merge_mark prep_mark Yxf)(functions guestAst)=true/\
Ye7 merge_mark prep_mark Yxf Yal=true/\
Ye7 merge_mark prep_mark Yxf Ys2=false/\
YeZ merge_mark Yal=[Ybo;Ybo;Ybo;Ybo].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example prep_split:exists c q,Ys2=Seq(Assign Local(strlit "cap")c)q/\excludes_site prep_mark Yxf q=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq YbN q/\excludes_site prep_mark Yxf q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example prep_marked:prep_mark Ys2=true.
Proof. reflexivity. Qed.
Example builder_loop_split:exists g1 g2 g3,Yh guestFn_update_builder_from_tx=
Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq(While outer_guard YdC) (Dec(strlit "outer")One Ye85 Ys2))))).
Proof.
do 3 eexists;change(Yh guestFn_update_builder_from_tx)with YpV;rewrite builder_entry_shape;unfold Ye89;
rewrite account_scan_shape;unfold Ye87;rewrite storage_tail_shape;reflexivity.
Qed.
Example site_marks:merge_mark Ybo=true/\prep_mark Ybo=false/\prep_mark YbN=false.
Proof. repeat split;reflexivity. Qed.
Example loop_scope:excludes_site prep_mark Yxf(While outer_guard YdC)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma none_code {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque Ys2 YdC excludes_site.
Lemma YkZT {F}(s u:state 64 F)p:code s=Yi ->excludes_site prep_mark Yxf p=true ->reached p s Ys2 u ->False.
Proof. intros C E R;pose proof(YaT _ _(proj1 prep_scope)p s _ u C E R)as Bad;rewrite prep_marked in Bad;discriminate Bad. Qed.
Local Ltac Yh0 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZR _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkZU {F}(sys st:state 64 F):
code sys=Yi ->reached Yal sys Ys2 st ->
exists inc b first z outer,reached Yal sys Ybo inc/\reached Ybo inc YbN b/\
Yl b=Yl inc/\reached YbN b(While outer_guard YdC)first/\Yl first=Yl b/\
evaluate(While outer_guard YdC,first)=(None,z) /\eval z Ye85=Some outer/\st=set_var(strlit "outer")outer z.
Proof.
intros C R;destruct merge_cut as(Closed&Root&Bad&Only);destruct site_marks as(_&N1&N2).
destruct(Yfm _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc5 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybo)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YP _ _ C _ _ Seen)as Ci.
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ys2=Ybo)in E;rewrite<-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybo inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybo inc YbN b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkZT t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YUu _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ys2=YbN)in E;rewrite<-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbN b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yh0 In4 Enter2. Yh0 In4 Enter2. Yh0 In4 Enter2. Yh0 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkZT _ _ _ Cf loop_scope In5). }
destruct(YkZR _ _ _ _ _ _ _ In5)as[(E&_)|(outer&Vo&_&In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yi)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e&r&Sp&Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_&E)|[In7|(w&Ew&In7)]].
- exact E.
- destruct(YkZS _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite<-Sp in In7;exact(YkZT _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists inc,b,first,z,outer;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|exact Same]]]]]]].
Qed.
End QdLq.

Module QdLr.
Import QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 QYJ QcnP QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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









Import QXX.






Import Qir Qah QBU.











Import QWA QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL.






Import QEv QbA Qdf Qe9 Qhv QkI Qem QwD Qrx QFY.







Import QbV QsF Qd5 QcB Qcd Qq8 Qfy QQU QQR QuM QBE QsX QYS QPE Qpv Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 Qbz QWq Qee QYH QYI Qy6 QzK Qa5 QEJ Qcj.

Import QMF QUB QVM QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU.

Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QGv QAB QYu QHo QaR QG Qaz Qvo QvW QtW QxF Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QaQ QaI QU Qad QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QdE QN QT Qaf QJ Qbu QbX QaO QaT Qqu Qco QbO Qay Qap Qaa Qac QdT Qdb QzS QeW QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 QOn Qrx QVK QWZ Qd7 Qem QcL.

Import QEv QbA QwD Qe9 QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QdE QW7 Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa Qac Qb30 QiC Qyk QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QzS QeW QUk QPR QcpI Qd36 Qd3P Qcan QMg QZO QM3 QL4 QaR Qd3Q.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Theorem YkZV packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal sys ->reached Yal sys Ybo en ->
reached Ybo en YbN b ->Yl b=Yl en ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard YdC,first_head)=(None,z) ->lower<=clock z ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbP sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
YjQH packet sys out en b bs pl rows n bo arr) ->
YdV start en bs arr ->
exists tx msg fence first owns,Y7 z bs tx msg fence first owns.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YRO start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivP start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbU b hp ws item)by(change(YbU(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&
ArrFloor&Warm&
Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&
Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&
Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaE _ _ _ _ ToEn);pose proof(YaE _ _ _ _ Build);pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Yivf start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivg ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YWG _ _ _ Code Route key J).
exact(YWG _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yix5 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir&DirFrame).
destruct(Yivh start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)YbA=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)YbA=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Yix1 sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,YIO Inner c l ->
forall p k,Private p k ->YU c l p k).
{ intros c l(q&Iq&Seg)p k Part.
destruct(Installed q Iq)as((_&Sep&_) &_).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(Yix6 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX(YIO Inner)
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yrv tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Yiei tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
set(Q:=YIO Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YZ q c l).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(Yei b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivo sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(Yix2 sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin&Transfer).
pose proof(Yf1G sys b
(YCo sys en b AcOrigin(YFQ en b Frame))Origin Pair0)as Pair.
destruct(Yix7 sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdQ b dir(YiJ c l)).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &_).
apply(Y0y en b dir(YiJ c l)Frame).
exact(Yipi en dir(YiJ c l)tx(Transfer _(proj2(proj2(Pos c l Seg))))). }
assert(Limit0:YdQ b dir(Yqk Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YEk b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0(q&Iq&Seg).
destruct(Installed q Iq)as((_&_&Away) &_).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:Yby b msg).
{ pose proof(YAg en b dir(w2n tx)Frame(proj1 Limits))
as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH8 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Yre b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaC en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(YqH en b w0 i0 Live(f_equal(@Yy _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:YaC b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YigQ item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx).
{ intros p k J;destruct(Each p k J)as(_&q& (SpanQ&_) &Seg);destruct(SpanQ p k Seg)as(A&B&C);split;[lia|auto]. }
pose proof(Yixg sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
pose proof(Yiga(fun p k=>YdG(Ydz arr)item p k \/Q p k)input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(fun _=>False)(fun p k=>seed p k \/Q p k)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _ F0=>False_ind _ F0)(fun _ F0=>False_ind _ F0)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable
(fun _ F0=>False_ind _ F0)U P Time ltac:(intros;exact Logic.I)
ltac:(intros;exact Logic.I)
ltac:(intros;exact Logic.I)
ltac:(intros;exact Logic.I)Logic.I Loop)as((((X&_&Reg&_) &_) &_) &_).
exists tx,msg,fence,first;eexists;exact(proj1(proj1 Reg)).
Qed.
End QdLr.

Module QFx.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QdLp QCT QdLq QdLr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YkZW(z:S)outer bs tx msg fence first owns:
mapped z ->Y7 z bs tx msg fence first owns ->eval z Ye85=Some outer ->
Ye7n(set_var(strlit "outer")outer z) (strlit "outer")4194304.
Proof.
intros M(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_& (Items&_) &_)V.
destruct(Ybl z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre&r&post&Is&Row).
assert(Rdy:Ybe z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct(Yg2C z hp tx _ r M Row Rdy)as((Dom&Cell) &pos&Slot&Le).
cbn[record_offset record_stride]in Dom,Cell,Le.
assert(Out:outer=ValWord(Yx r)).
{ unfold Ye85 in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as<-;reflexivity. }
subst outer;exists(Yx r),pos;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|refine(N.le_trans _ _ _ Le _);vm_compute;discriminate].
Qed.
Theorem YkZX input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yk0Y start lower ->
forall sys st,reached QG.entry_call start Yal sys ->reached Yal sys Ys2 st ->lower+1<=clock st ->
Ye7n st(strlit "outer")4194304.
Proof.
intros D start U P Scans sys st Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YkZU sys st(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z&outer&Route&Build&Frame&Visit&Entry&Loop&V&Same).
assert(Tz:lower+1<=clock z)by(rewrite Same in Time;exact Time).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YEH input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdV start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YRO start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj61 start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQN out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)
as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(YkZV out input ctxt s0 k sys inc b fh z bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&owns&Tabs);[|exact Before|].
{ intros o Init To;exact(YjQN out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected
(YjQM out sys inc b bs pl rows n bo arr Frame Work)). }
rewrite Same;refine(YkZW z outer bs tx msg fence first owns _ Tabs V).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Route(Yn _ _ _ _ _ _ Build Visit))))as Mf.
exact(YQ _ _ _ _ Loop Mf).
Qed.
End QFx.

Module QE6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Definition YE3(_:InputBlob)(_:list(stcname*struct_info))(s0:state 64 HostMemory.HostMemory)k:Prop:=
let start:=set_clock k s0 in Yo8 start/\YLM start/\YjxL start.
Definition YkZY:=Eval vm_compute in match Y6p YkSg YkZG with Some t=>t|None=>0 end.


Local Opaque YkZY YkZG YkSg Y6p Ys2 Yal YhM.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
 
Theorem YkZZ:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->YkZ9 Yal sys 4194304).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 1 _ Yc3)(Yqv 1 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root st At Ms A.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+1)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YkZN input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YkZX input ctxt s0(k+1)0 D U1 P1 Scans(Yhw 1 sys) (Yhw 1 st)
(Yos 1 _ _ _ _ Root) (Yos 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.


 


End Facts.
End QE6.

Module Q7B.
Import Qaq QY Qad Qfi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QhV QnM Qas Qa5 QaH Qec Qej QdA Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import Qaxz Qb58 Qaw9 QaI Qaks Ql0 QbpC QCS Qco Qay0 QaH QbpE QxF Qbnb Qw2 QiH QeP QtN QzD Qbnl QaR QvW QdLp Qa5j.
 
Theorem YkZa {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:
code initial=Yi ->reached QG.entry_call initial Yb3 s ->
reached Yb3 s YgL scan ->Y7 s bs tx msg fence first owns ->
Yix s tx hp outer sources ->YkE s scan tx ->
Ya scan(strlit "inner")inner ->
exists row,List.In row sources/\Yx row=inner/\Yau row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(Yh4O initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr&Addr&_).
destruct Directory as(Ts&Slot&Row0&Terminal).
destruct Snap as(Dom&Endian&Kept).
pose proof(proj2 Kept hp outer(proj1 Row0)(proj2 Slot))as Words.
pose proof(Yep s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(YWo s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(YeJI scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(YP _ _ Code _ _ Root)as C.
destruct(YeOv Yb3 initial s scan storage_outer_scan_scope Code Root At)
as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
rewrite Addr in Address;injection Address as<-;unfold Ya in Inner;rewrite Inner in Ptr;injection Ptr as<-.
pose proof(YeOz s y tx(Yx outer)C Ts Slot Y)as Tab.
destruct(YeP4 y(strlit "outer")(strlit "i")ls rt(Yx outer)
(YP _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybe(set_locals ls(dec_clock y))hp outer).
{ apply(Ydi2 scan _ hp outer Ready);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(Yeve _ _ hp outer i addr inner View Arg Ord Row)as(count&leaf&Count&Ix&Selected&Key&Value&_).
assert(Entry:exists count i leaf,Yan scan(Yx outer)24 count/\w2n i<w2n count/\memory scan(Yfl(array_order(table_arrays_at outer))i)=Word leaf/\memory scan(YbO(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(YeP5(Yl scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt&ord&j&Rd&Lt&Order&V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row&Member&Place&Width).
exists row;exact(conj Member(conj Place Width)).
Qed.


Definition inner_limit:N:=5242877.
Lemma YkZb stride:8<=stride ->YDJ stride<=inner_limit.
Proof.
intro S;unfold YDJ,inner_limit;change(2952790016-2701131776-88)with 251658152.
pose proof(N.Div0.div_le_mono 0 0 1);pose proof(N.div_le_compat_l 251658152 48(stride+40)ltac:(lia))as H1.
change(251658152/48)with 5242878 in H1;lia.
Qed.
End Q7B.

Module QdLs.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k QoW QcV QWW QbS Qc2 Qqt Qat QbW QbK QT QN QkJ Qa3I QxA Qzh.
Open Scope N_scope.
 
Definition body_of(f:mlstring):prog 64:=match FLOOKUP Yi f with Some(_,(p,_))=>p|None=>Skip end.
Local Opaque Yi Ymv.
Lemma YkZc {F} L f n:@Yds F L ->@Ycm F YI(body_of f)n ->@Yds F(YafE L f n).
Proof.
intros E B g ps p sh m D P;unfold YafE in P;destruct(decide _)as[->|Ne].
- injection P as<-;unfold body_of in B;rewrite D in B;exact B.
- exact(E _ _ _ _ _ D P).
Qed.
Definition requote(L:mlstring->option N)f:=match Ymv L 2(body_of f)with Some n=>YafE L f n|None=>L end.
Lemma YkZd {F} L f:@Yds F L ->@Yds F(requote L f).
Proof.
intro E;unfold requote;destruct(Ymv _ _ _)as[n|]eqn:Q;[|exact E].
exact(YkZc _ _ _ E(YaIb _ _ E _ _ Q)).
Qed.
Local Transparent Yi Ymv.
Definition YkZe:=requote(requote(YafE(YafE(YaX Yatr)(strlit "memeq")YkPZ)(strlit "htab_set")YkRI)(strlit "htab_get"))(strlit "htab_union_into").
Definition YkZf:=Eval vm_compute in match Ymv YkZe 2(Yh guestFn_merge_tx_into_block)with Some n=>n|None=>0 end.
Example cheap_merge_checked:Ymv YkZe 2(Yh guestFn_merge_tx_into_block)=Some YkZf.
Proof. vm_compute;reflexivity. Qed.
Example cheap_bodies:body_of(strlit "memeq")=Yh guestFn_memeq/\body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. split;vm_compute;reflexivity. Qed.
Local Opaque Yi Ymv Yatr affine_prices YaX requote YafE YkRI YkPZ body_of.
Lemma cheap_env {F}:@Yds F YkZe.
Proof.
apply YkZd,YkZd,YkZc;[apply YkZc;[exact Yatu|]|].
- rewrite(proj1 cheap_bodies);exact Ya57.
- rewrite(proj2 cheap_bodies);exact YkRK.
Qed.
Theorem YkZg {F}:@Ycm F YI(Yh guestFn_merge_tx_into_block)YkZf.
Proof. exact(YaIb YkZe 2 cheap_env _ _ cheap_merge_checked). Qed.
End QdLs.

Module QdLt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ Qat QaE Qc7 QbS QbW Qnn QbK QcV QkJ QBB Qa5h Qav Qa5c Qa5Z Qa5f Q5z Qa5i QGl QWk Q4R QWW QjN QaN QU QaZ QaH Qa5b Qa5g QnM Qvx QhV QGz QI5 QJ Qaa QuO QGj.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import finite_map.
Import QpD Qas8 QGZ Q7B QdLs.
Open Scope N_scope.
Local Opaque Yi evaluate.
 
Definition YkZh {F} root(start:state 64 F)limit:=count_at_site root start YgL(strlit "inner")limit.
Definition YkZi:=Eval vm_compute in match Ymv Y9O 0 Yi5 with Some n=>n|None=>0 end.
Example mapped_inner_row_checked:Ymv Y9O 0 Yi5=Some YkZi.
Proof. vm_compute;reflexivity. Qed.
Definition YkZj:=Eval vm_compute in Ye7m YkZi inner_limit.
Example both_inner_work_checked:Ye7m YkZi inner_limit=YkZj.
Proof. vm_compute;reflexivity. Qed.
Definition YkZk(n:N) (p:prog 64):option N:=match p with Dec key _ _ _=>if decide(key=strlit "icap")then Some n else None|_=>None end.
Definition YkZl:=Eval vm_compute in match region_quote(YkZk YkZj) (fun _ _=>None)Y9O YCX with Some n=>n|None=>0 end.
Example both_outer_row_checked:region_quote(YkZk YkZj) (fun _ _=>None)Y9O YCX=Some YkZl.
Proof. vm_compute;reflexivity. Qed.
Example one_scan n:marked_regions(YkZk n)YCX=[(YgL,n)].
Proof. reflexivity. Qed.
Definition YkZm row limit:=1+(YI Ye80+
(1+(YI Ye81+(1+(Ye7w row limit YCX+YI Ye7y))))).
Definition YkZn:=region_quote(YkZC(YkZm YkZl 4194304))YkZD Y9O(Yh guestFn_update_builder_from_tx).
Definition YkZo:=Eval vm_compute in match YkZn with Some n=>n|None=>0 end.
Example both_builder_checked:YkZn=Some YkZo.
Proof. vm_compute;reflexivity. Qed.
Definition YFb:=6+YkZo+YkZf.
Example both_merge_checked:Ymv(YbqP YkZo YkZf)0 YhM=Some YFb.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ymv region_quote marked_regions Y9O YkZo YkZf YkZl YkZj YkZi YS8 YCX Yi5 YkZC YkZk counted_loop_extra.

Lemma YkZp {F}:@Y3m F Yi5 YkZi.
Proof. exact(Yati YS8 Yatk Y9O 0 YkZ2 _ _(f_equal snd storage_scan_checks)mapped_inner_row_checked). Qed.
Lemma YkZq {F} (s t:state 64 F)limit r k:mapped s ->Y8 s ->Ya s(strlit "j") (n2w 0) ->
Ya s(strlit "icap")limit ->evaluate(Ye7k,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Ye7k s=Some k ->
k<=YI Ye7k+(YI Ye7k+YkZi)*w2n limit.
Proof.
intros M A Zero Upper Run Good W.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l,Ye7h].
eapply(@Ye7i F Ye7k s(strlit "j") (strlit "icap")Yi5 YkZi(@Y8 F)).
- intros;assumption.
- intros st u Map Order B;exact(YvZ _ Yatk _(f_equal snd storage_scan_checks) (dec_clock st)u None Map Order B I).
- exact(f_equal(fun x=>fst(fst x))storage_scan_checks).
- exact(f_equal(fun x=>snd(fst x))storage_scan_checks).
- apply reached_root.
- exact M.
- exact A.
- exact Zero.
- exact Upper.
- intros st v _ Map Order _ _ _;exact(YkZp st Map Order).
- exact Run.
- exact Good.
- exact W.
Qed.
Lemma YkZr {F} (s t:state 64 F)limit r k:mapped s ->Y8 s ->Ye7n s(strlit "inner")limit ->
evaluate(YgL,s)=(r,t) ->r<>Some TimeOut ->source_work YI YgL s=Some k ->
k<=Ye7m YkZi limit.
Proof.
intros M A(tab&pos&Inner&Slot&Count).
unfold Ye7m;rewrite storage_scan_shape,<-N.add_assoc.
eapply YqP;intros v V u o h.
pose proof(YOJ _ _ _ _ _ Inner Slot V)as ->.
eapply YqP;intros z Z finish res j;cbn[eval]in Z;injection Z as<-;intros Run Good Work.
assert(J:Ya(set_var(strlit "j") (ValWord(n2w 0)) (set_var(strlit "icap") (ValWord pos)s)) (strlit "j") (n2w 0)).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(U:Ya(set_var(strlit "j") (ValWord(n2w 0)) (set_var(strlit "icap") (ValWord pos)s)) (strlit "icap")pos).
{ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity. }
pose proof(YkZq(set_var(strlit "j") (ValWord(n2w 0)) (set_var(strlit "icap") (ValWord pos)s))_ _ _ _ M A J U Run Good Work)as C.
eapply N.le_trans;[exact C|apply N.add_le_mono_l,N.mul_le_mono_l,Count].
Qed.
Lemma YkZs {F} root(start:state 64 F):YkZh root start inner_limit ->YDx(YQT root start)YCX YkZl.
Proof.
intros Tables;refine(Y5W(YkZk YkZj) (fun _ _=>None)Y9O
(YQT root start) (arena_check YS8)_(YkZH root start)_ _ _ _ both_outer_row_checked).
- intros a s b u S M[R A]Step;split;[eapply reached_child;eassumption|exact(@Yatf F YS8 _ _ _ _ Yatk S M A Step)].
- apply YUJ;intros p j H;rewrite one_scan in H;destruct H as[E|[]];injection E as<- <-.
intros st r t k[R A]M Run Good W;rewrite<-both_inner_work_checked;exact(YkZr st t inner_limit r k M A(Tables _ R M A)Run Good W).
- apply Yath;[discriminate|exact(f_equal(fun x=>snd(snd x))builder_outer_controls)].
Qed.
Lemma YkZt {F} root(start:state 64 F)row limit:YDx(YQT root start)YCX row ->
YkZ9 root start limit ->YDx(YQT root start)Ys2(YkZm row limit).
Proof.
intros Row Tables s r t k[R A]M;destruct(Tables _ R M A)as(tab&pos&Outer&Slot&Count).
rewrite prep_shape in R|-*;unfold YkZm;apply Yc2D;intros v V C.
pose proof(YOJ _ _ _ _ _ Outer Slot V)as ->.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ C))as AfterCount.
apply Yc2D;intros z Z J;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ AfterCount(seq_right_run _ _ _ _ J))as BeforeLoop.
apply(@Ye7x F root start _ YCX Ye7y pos row(YI Ye7y)limit).
- exact(f_equal snd builder_outer_controls).
- exact Row.
- exact(Ye84 _ _).
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Theorem YkZu {F} root(start:state 64 F):YkZ9 root start 4194304 ->YkZh root start inner_limit ->
YDx(YQT root start) (Yh guestFn_update_builder_from_tx)YkZo.
Proof.
intros Tables Inner;refine(Y5W(YkZC(YkZm YkZl 4194304))YkZD Y9O
(YQT root start) (arena_check YS8)_(YkZH root start)_ _ _ _ both_builder_checked).
- intros a s b u S M[R A]Step;split;[eapply reached_child;eassumption|exact(@Yatf F YS8 _ _ _ _ Yatk S M A Step)].
- apply YUJ;intros p j H;rewrite one_region in H;destruct H as[E|[]];injection E as<- <-;exact(YkZt root start YkZl 4194304(YkZs root start Inner)Tables).
- apply Yath;[|exact(f_equal fst incorporation_arena_checks)].
intros g b Safe extra L s r t k[_ A]M;exact(Yati YS8 Yatk Y9O 2 YkZ2
(While g b)_ Safe(YkZK _ _ _ _ _ L)s M A r t k).
Qed.
Lemma YkZv {F} (valid:prog 64 ->state 64 F ->Prop)b:
YDx valid(Yh guestFn_update_builder_from_tx)b ->
YaN2 valid(YbqP b YkZf).
Proof.
intros B f ps p sh n L Q;unfold YbqP in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;intros s r t k _ M;exact(@YkZg F s r t k M).
Qed.
Theorem YkZw {F} root(start:state 64 F):YkZ9 root start 4194304 ->YkZh root start inner_limit ->
YDx(YQT root start)YhM YFb.
Proof.
intros Tables Inner;refine(@QJ.YaN5 F(YQT root start) (arena_check YS8)_(counted_loop_extra(YbqP YkZo YkZf)0)_(YkZv _ _(YkZu root start Tables Inner))YhM _ _ both_merge_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Yatf F YS8 _ _ _ _ Yatk S Ms A Step)].
- apply Yath;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaEE _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QdLt.

Module QdLu.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag QcD QJ QT QN.
Open Scope N_scope.
Import Qaf QfF Qeu Qax.
Import Ast.
Local Opaque Yi evaluate.
 
Section Timed.
Context {F:Type} (lower:N) (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition timed_frame p:=forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->YXH r ->lower<=clock t ->P(Yl s) ->P(Yl t).
Definition YkZx allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->P(Yl s) ->P(Yl t).
Hypothesis Code:code start=Yi.
Lemma timed_frame_loop g b:timed_frame b ->timed_frame(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good Cut Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I Cut Initial)|exact(D Good Cut Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good Cut(D I ltac:(pose proof(evaluate_clock _ _ _ _ E);lia)Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_timed_frame special allow:YkZx allow ->
(forall p,special p=true ->timed_frame p) ->
forall p,checked_frame_control special allow p=true ->timed_frame p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;
try solve[apply timed_frame_loop,IHp,Q].
all:intros st t r R E Good Cut Initial;pose proof(YP _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good Cut Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good Cut Initial)|];apply(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good Cut);exact(D I ltac:(pose proof(evaluate_clock _ _ _ _ E);lia)Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Cut Initial)|exact(IHp2 B _ _ _ BR E Good Cut Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact(D Cut Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D Cut Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good Cut(D ltac:(pose proof(evaluate_clock _ _ _ _ Body)as BC;change(clock z<=clock u)in BC;first[change(lower<=clock z)in Cut|idtac];lia)Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;exact Initial];destruct(_&&_)%bool;injection E as<- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;exact Initial.
Qed.
End Timed.
Lemma YkZy {F}(s:state 64 F):clock(dec_clock s)<=clock s.
Proof. change(clock s-1<=clock s);lia. Qed.
Lemma YkZz {F} ls(s:state 64 F):clock(set_locals ls(dec_clock s))<=clock s.
Proof. change(clock s-1<=clock s);lia. Qed.
Section Reach.
Context {F:Type} (lower:N) (mark:prog 64->bool) (allow closure:mlstring->bool)
(root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(YaG mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:YkZx lower root start P allow.
Hypothesis Special:forall p,mark p=true ->timed_frame lower root start P p.
Hypothesis Inside:forall p s q u,mark p=true ->reached root start p s ->child_run p s q u ->excludes_site mark closure q=true.
Local Abbreviation check:= (checked_frame_control mark allow).
 
Lemma Yka0 target s:
check root=true ->P(Yl start) ->reached root start target s ->mark target=true ->lower<=clock s ->P(Yl s).
Proof.
intros Checked Initial Reach Observe.
pose proof(checked_timed_frame lower root start P Code mark allow Calls Special)as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true/\ (lower<=clock s ->P(Yl s)))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YP _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YC7 _ _ Table _ _ _ _ C Step Closed)|].
destruct(mark p)eqn:Mk;[left;exact(Inside p x q y Mk Visit Step)|].
destruct Step;cbn[checked_frame_control]in Check;rewrite Mk in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. intro Cut;eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Cut|apply Bound;pose proof(evaluate_clock _ _ _ _ H);lia].
- destruct(negb _);right;tauto.
- left;eapply Yeq;[exact Table|exact C|eassumption|apply Subs].
destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply Yeq;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;[assumption|]. intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkZy _))).
- right;split;[cbn[checked_frame_control];rewrite Mk;exact Check|]. intro Cut.
eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Cut|exact(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H2)(YkZy _))))].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. intro Cut. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit
(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Cut(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H0)(YkZz _ _))))). }
intro Cut;destruct Path as[Closed|[_ Safe]];[pose proof(YaT _ _ Table target s target s(YP _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact(Safe Cut)].
Qed.
End Reach.
End QdLu.

Module QdLv.
Import QcuL QDA.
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
Import Qayr QaA Qc2v QbV Qc4e Qc4i QeG Qar QhV QnS QT Qc4c QbG Qan QI1 Qaj Qg6 QfH QxP Qb66 Qc3T QQ Qa8 QmF QAJ QcB Qab Qai QJ Qac QcuW Qcan QMg Qcao Qdr Qcap Qjz Qaa QaR Q1x Qaq QG Qaz Qvo QzK Qy6 QxF QfP QsX Qco QbO Qbnb Qc4d QLL.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
 

 
 

Import QdLu.
Theorem Yka1(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->Ybz u msg in
let Carry:=fun u=>Ykq b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->Y4C bs buf p k) ->WarmAt b ->Carry b ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YdC,first_head)=(None,mid) ->
Inv mid/\(YcG b bs ->YcG mid bs) /\WarmAt mid/\Carry mid/\YkE b mid tx/\account_snapshot b mid bs tx/\Yod b bs bo arr tx buf lo mid/\(forall a,YB tx 72 a ->memory mid a=memory b a).
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed AV AE AL.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yaj bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yh3p u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;exact(proj1(proj2(Above p l S))). }
refine(Yiga reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcG b bs ->YcG u bs) /\WarmAt u/\Carry u/\YkE b u tx/\account_snapshot b u bs tx/\Yod b bs bo arr tx buf lo u/\(forall a,YB tx 72 a ->memory u a=memory b a))
D Base Root Sys Build AV AE KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YTT b tx)(conj(Yjj b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))AL).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(Ynh u v bs E(Link R))|];split;[intros Eq Fit;change(Ybz(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YDj b u v tx E Snap)|];split;[exact(YdZ b u v bs tx E Emp)|];split;[split;[exact(YLP u v bs tx buf arr E C1)|split;[exact(YpE u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhVQ start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base
(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build(Yn _ _ _ _ _ _ Xr At)Ex Msg
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(Yeau x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(Yigc start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YiPX reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(Yigg reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(Yigi reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YH6 b u z _ _ tx Snap Ex Outer)|].
split;[exact(Yci b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhU1 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)YbA=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))YbA=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaH=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YWO reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(Yp3 x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YLP(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(Ynh fin _ bs(Id fin)).
exact(YhVZ input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align
(YnK(Yl caller)u msg eq_refl Sc) (Ynh(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(Yigh reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap
(Yei x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybz fin msg);exact(Yige reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align
(YnK(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov
(conj RegU(conj SpanU(conj SepU(conj eq_refl(YCW u u eq_refl)))))Align
(YnK(Yl caller)u msg eq_refl Sc)(YpE(Yl caller)u bs _ eq_refl C2)
K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YOR u fin tx/\account_snapshot u fin bs tx) /\Yj8(Yl fin)bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YDj b fin _ tx(Id fin)).
exact(YH6 b u fin _ _ tx(YDj b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdZ b fin _ bs tx(Id fin)(Yci b u fin bs tx(YdZ b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YLP fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiPZ reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align
(YnK(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(Yigf reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
apply(Ynh fin _ bs(Id fin)).
exact(YhVS u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Ynh(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybz fin msg).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YWO reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(Yigd reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct(Yo0 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhVO u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su
(YpE(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YOR u fin tx/\account_snapshot u fin bs tx) /\Yj8(Yl fin)bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YDj b fin _ tx(Id fin)).
exact(YH6 b u fin _ _ tx(YDj b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdZ b fin _ bs tx(Id fin)(Yci b u fin bs tx(YdZ b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YWO reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yzm(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YWO reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YLP(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YLP fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiPY reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.

Theorem Yka2(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):
let Carry:=fun u=>Ykq b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\Yby u msg) /\Yoa b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\Yby u msg) /\Yoa x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->
Ybz b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YdC,first_head)=(None,mid) ->
Inv mid/\(YcG b bs ->YcG mid bs) /\Ybz mid msg/\Carry mid/\YkE b mid tx/\account_snapshot b mid bs tx/\Yod b bs bo arr tx buf lo mid/\(forall a,YB tx 72 a ->memory mid a=memory b a).
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed AV AE AL.
assert(Above:forall p k,sources p k ->Y4C bs buf p k).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);unfold Y4C;lia. }
destruct(Yka1 reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed AV AE AL)
as(At&Link&Order&Rest).
exact(conj At(conj Link(conj(Order eq_refl Fit)Rest))).
Qed.
End QdLv.

Module QdLw.
Import QcuL QSA Qdr QDA QM3 QAb QzO QiC QBE QxF Qg6 Q1x QI1 Qcaj QHo Qir Qah QU Qaq QaM Qcal Qpf QfJ Qbi Qsk.
Import HostMemory.
Import Qag QuM QvW Qd5 QsF Qas Qcak QtW Qq8 Qca7 Qs9 Qac Qw3 QKw.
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
Import QaA QcM Qfn Qw7 QbV QeG Qar QhV Qem QT QbG Qan QcuX QfH QMg Qcar Qa8 QmF QAJ QcB Qai Qaf QJ Qcd Qb9 Qfy Qcas QGv QnJ Qcat Qcau QLx QpL Qjz Qaa QN QG Qaz Qvo Qkj Qy6 QsX Qco QbO Qad Qcj Qcav Qcax QaR QBh.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.

 
Definition prior_account_transport(b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:=
forall p k,Y4C bs buf p k ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k).

Import QdLv.
Theorem Yka3 input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop)
(Included:forall p k,original p k ->seed p k)
(HighSubset:forall p k,YdG(Ydz arr)item p k ->reserve p k):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YF2 item original(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YdC,first_head)=(None,mid) ->
reached YbN b Yb3 mid ->
let High:=YdG(Ydz arr)item in
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
account_snapshot b mid bs tx/\YkE b mid tx/\
Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\
Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
(forall a,YQs ws bs a ->memory mid a=memory b a) /\
Yb8(YdG(Ydz arr)item)b mid/\
(forall p k,YdG(Ydz arr)item p k ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k
(fun c l=>c=p/\l=k)) /\
Y7 mid bs tx msg fence first High/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydm mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,
Yo tailfin hp0/\Yix tailfin tx hp0 outer sources/\
Yic tailfin hp0 sources(YdB sources) /\
(forall w q,YaC en w q ->Yav(YdB sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yav(YZ r)q) /\
Ygl tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->
Yav(YF5(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yix mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
(forall p k,YdB sources p k ->original p k) /\
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence)
(YdB sources) /\
Ybz mid msg/\
Yic mid hp0 sources(YdB sources) /\
Yic mid hp0 sources X) /\
Yg3 mid ws bs pl(Ydz arr)High item/\
(forall p k,High p k ->YLN buf tx packet p k) /\
Y3V(Ydz arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\
(88<=w2n pl ->(forall p k,High p k ->seed p k) ->
Y3W(Ydz arr)mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands(ReadEntry&ZoneEntry)LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
assert(AtBuild:forall w q,YaC en w q ->YaC b w q).
{ intros w q Q;exact(YqH en b w q Q(f_equal(@Yy HostMemory.HostMemory)Frame)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal(@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:YkB b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Entry as(w&q&Gaps&Placed&Cache&Group).
exists w,q;exact(conj Gaps(conj(Yom en b w bs Frame Placed)(conj(AtBuild w q Cache)
(YuN en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(Yhcb en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(Yiey bs buf item arr ltac:(unfold lo in L;change(w2n YG)with 2701132496 in L;lia)
Order(proj2(Bands ws item LiveEntry)))as Slabs.
destruct(Yigk input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor
D Root(Yn _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before Order(proj1 Ord)L)as(Range&Selected&Words).
assert(C:code en=Yi)by exact(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k(pieces:word 64->N->Prop),
(forall c l,pieces c l ->c=p/\l=k/\Y4C bs buf c l) ->
Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces ->
(account_snapshot b mid bs tx/\YkE b mid tx/\Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
Tables mid/\forall a,YQs ws bs a ->memory mid a=memory b a) /\
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(Yka1 reserve input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(YQs ws bs)seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Parts c l J)as(-> & -> &_);lia)
(fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm)Seed AV AE AL)
as(((AtMid&SepAt) &Desc&Keep) &Linked&_&Next&Snapshot&StableB&CarryAt&TxAt).
split;[do 8(split;[assumption|]);exact Keep|exact Next]. }
split.
{ intros p k Above Seed;refine(proj2(Walk p k _ _ Seed)).
intros c l(-> & ->);auto. }
assert(One:forall p k(pieces:word 64->N->Prop),
YdN b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ ps rs zs=>Ycw ps rs zs p k) ->
(forall c l,pieces c l ->c=p/\l=k/\YdG(Ydz arr)item c l/\Y4C bs buf c l) ->
(account_snapshot b mid bs tx/\YkE b mid tx/\Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
Tables mid/\forall a,YQs ws bs a ->memory mid a=memory b a) /\
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun _ _=>False)).
{ split;[exact Slab|split].
- refine(Yej b bs tx msg fence first _ _(proj1 Slab)_);intros c l[H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_&hp&ps&rs&zs&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_&Scratch&_).
intros top ix Ptr R N c l d j[Bad|Buf]Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(Ya7 b top hp ix index(YaQ b top ix R)
(YaQ b hp index Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(Yigl b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)
as(_&Rt&_&Apart).
assert(Seed:Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(Yej b bs tx msg fence first _ _ Rt _).
intros c l[O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j[J|Buf]Seg;refine(Apart h r H R Name c l d j _ Seg).
+left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> &_&Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx/\YkE b mid tx/\Yby mid msg/\Yoa b mid tx/\
(YcG b bs ->YcG mid bs) /\Yod b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
Tables mid/\forall a,YQs ws bs a ->memory mid a=memory b a).
{ destruct Init as(X&_& (R&_) &_).
destruct R as(T&hp&ps&rs&zs&old&fresh&ix&Facts).
refine(proj1(One packet(w2n stop-w2n packet) (fun _ _=>False)_ ltac:(intros c l[]))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&Heat) &_) &IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB&Snapshot&SepAt&Desc&Linked&CarryAt&TxAt& (Y&Ext&RegY&WorkY) &Keep).
do 8(split;[assumption|]).
assert(All:forall p k,YdG(Ydz arr)item p k ->
Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)).
{ intros p k J;pose proof(Slabs p k J)as Above.
pose proof(YhcZ b dir ws item Zones Live p k(proj1 J))as Buff.
destruct Init as(X&_& (R&_) &_).
assert(Span:88<=w2n p/\24<=k/\forall h,Yo b h ->w2n p+k<=w2n h).
{ destruct Live as(h&H&_&_&BaseW&_&_&_&Older&Ready).
pose proof(YIt b h item p k(YaQ b h item Ready)(proj1 J))as B.
unfold sourceBase in BaseW;split;[lia|split;[lia|]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia. }
pose proof(Qcat.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns p k ws item
(Yei b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)Layout Live(proj1 J)Span Buff)as S.
assert(Side:Y4C bs buf p k)by(unfold Y4C;lia).
refine(proj2(One p k(fun c l=>c=p/\l=k)S _)).
intros c l(-> & ->);auto. }
split.
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- split;[exact All|].
destruct(Yigw b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Y item High
(proj1 RegY) (fun p l Q=>proj1 Q)All)as(Runtime&Together).
split;[exact Runtime|exists Y;refine(conj Ext(conj RegY(conj WorkY _)))].
destruct Iterator as(h0&outer&sources&hp&old&fresh&warm&SeedParts&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Both).
pose proof(fun r I W=>proj2(Both r I W))as Sep.
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep _)))))))).
destruct(Yiej tailfin en b tx packet h0 outer sources Published Frame Dir Rows)as(DirB&RowsB).
pose proof(proj1(proj1 RegY))as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
split;[exact(YLQ b mid tx h0 outer sources DirB Snapshot TsMid)|].
split.
{ pose proof(fun r I W=>proj1(Both r I W))as Above;split;[exact Above|split;[intros p k J;exact(proj2(SeedParts p k)(or_intror J))|]].
assert(Packet:Yl8 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)).
{ destruct Init as(X&_& ((T&h&ps&rs&zs&os&fs&ix&Facts) &_) &_).
exists h,ps,rs,zs,os,fs,ix.
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&_) &_) &IX).
do 17(split;[assumption|]);exact(conj Pkt IX). }
destruct(Yieh tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 sources
SourcePub Look Rows Ptr Sep Above Size FitPacket Packet Limits Warm Frame)as(Inside&Seed).
pose proof SourcePub as((h&_&_&_&H&_&_&_&_&MF&Fst&Limit&_) &_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Yka2 reserve input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib
(YQs ws bs)seed(w2n h0-w2n fence) (YdB sources)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Inside c l J);lia)Warm ltac:(lia)Seed AV AE AL)
as(_&_&OrderMid&Next&_).
refine(conj Next(conj OrderMid _)).
pose proof(proj1(proj2(proj2 Next)))as Saved.
specialize(RowsB ltac:(intros c l J;destruct(Inside c l J);unfold YU;lia)).
split.
- exact(proj2(Yiek b mid tx h0 outer sources _ DirB RowsB Snapshot TsMid(fun _ _ J=>J)Saved)).
- exact(proj2(Yiek b mid tx h0 outer sources Y DirB RowsB Snapshot TsMid
(fun p k Part=>Ext p k(Included p k(proj2(SeedParts p k)(or_intror Part))))Saved)). }
assert(PW:w2n pl+64<=w2n ws).
{ refine(YigY input ctxt s0 fuel lower out pl YbN b ws item D U P Root _ PLName
(Yn _ _ _ _ _ _ Sys Build)Live).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ Sys Build)).
pose proof(evaluate_clock _ _ _ _ AL);pose proof(YaE _ _ _ _ AV);lia. }
destruct Owner as(w&q&_&Place&Cache&Group).
destruct(live_cache_unique b ws item w q Live Cache)as(-> & ->).
pose proof Group as(_&_&_&_&_&_&_&_&TF&FM&_).
destruct(YiPw b ws item bs arr tx packet ltac:(unfold sourceBase in Msg;unfold lo in L;change(w2n YG)with 2701132496 in L;lia)
Order ltac:(lia)ltac:(lia)Live Place(proj1(Bands ws item LiveEntry)))as(Data&Out).
assert(MidData:Yg3 mid ws bs pl(Ydz arr)High item).
{ refine(YiPx b mid ws bs pl(Ydz arr)High item Live
(YbD _ _ _ _ Site)(Qsk.reached_byte_order _ _ _ _ Site)_ _
(YigZ b ws bs _ pl _ _ item PW Live Data)).
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- intros a A1 A2;exact(Keep a(or_introl(conj A1 A2))). }
assert(Band:forall p k,High p k ->YLN buf tx packet p k).
{ refine(YigR bs arr buf tx packet(Ydz arr)item _(proj1(Bands ws item LiveEntry))Slabs).
unfold lo in L;change(w2n YG)with 2701132496 in L.
rewrite YiPv by lia;lia. }
refine(conj MidData(conj Band _)).
assert(Narrow:Yxj mid dir buf tx High).
{ intros hp1 ix P1 G1 R1 c len S1.
destruct(proj1(proj2 RegY)hp1 ix P1 G1 R1 c len S1)as(A1&B1&C1&D1).
exact(conj A1(conj B1(conj C1(fun p k J=>D1 p k(HighSubset p k J))))). }
pose proof(Yigj b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(Ydz arr)Y sources item All Narrow
(fun p k J q len S=>Peer ws item LiveEntry q len p k S(proj1 J))Runtime Together)as Ready.
split;[exact Ready|].
intros PlLow SeedHigh.
refine(YigX(Ydz arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
Y sources ws item PlLow _(fun p k J=>Ext p k(SeedHigh p k J))MidData Band Ready).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof(YP _ _ C _ _ Build)as Cb0.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YbN b _ _ Cb0 eq_refl Site)).
exact Name.
Qed.
End QdLw.

Module QdLx.
Import QnM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhV Qjw Qco Qoe QdT Qac QfF Qeu Qaf QN QT QJ Qaa.

Import Qaxe Qaxv Qaxu.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxe Qjw QhV Qaxu Qaxv QnM QaE1 Qeu Qaf Qac QN QJ Qax Qc46 Qc48 QUc QG QdLu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
 
Lemma Yka4 f:Yv7 YeNu f=true ->YP3 f=true.
Proof.
intro H;apply existsb_exists in H as(name&Entry&Eq);apply bool_decide_spec in Eq;subst f.
cbn[YeNu List.In]in Entry;repeat(destruct Entry as[<-|Entry];[vm_compute;reflexivity|]);contradiction.
Qed.
Lemma Yka5 {F} lower root(start:state 64 F)P:code start=Yi ->
YkZx lower root start P(Yv7 YeNu).
Proof.
intros Code f vs cmd ls rt Read Lookup on off result At Exec Cut Kept.
unfold Yv7 in Read;apply existsb_exists in Read as(name&Listed&Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yl off=Yl on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item).
exact(YHX(Yh guestFn_htab_item)eq_refl on off _(YP _ _ Code _ _ At)Exec).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq).
exact(YHX(Yh guestFn_u256_eq)eq_refl on off _(YP _ _ Code _ _ At)Exec).
Qed.
Lemma Yka6 {F} lower root(start:state 64 F)P:code start=Yi ->
YkZx lower root start P(Yv7 YeNt) ->YkZx lower root start P YeNv.
Proof.
intros Code Writes f vs cmd ls rt IsCall Lookup;unfold YeNv in IsCall.
apply Bool.orb_true_iff in IsCall as[Read|Write];[exact(Yka5 lower root start P Code f vs cmd ls rt Read Lookup)|exact(Writes f vs cmd ls rt Write Lookup)].
Qed.
Lemma Yka7 {F} lower root(start:state 64 F)P key sh exp body:
timed_frame lower root start P body ->timed_frame lower root start P(Dec key sh exp body).
Proof.
intros Body s t r At Run Good Cut Inv;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s exp)as[v|]eqn:V;[|injection Run as<- <-;exact Inv].
destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H|injection Run as<- <-;exact Inv].
destruct(evaluate(body,_))as[o u]eqn:E;injection Run as<- <-.
exact(Body _ _ _(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V H))E Good Cut Inv).
Qed.
Theorem Yka8 {F} lower(inner:state 64 F)P:code inner=Yi ->
(forall x,reached YgL inner Yi5 x ->P(Yl x) ->
YkZx lower Yi5 x P(Yv7 YeNt)) ->
timed_frame lower YgL inner P YgL.
Proof.
intros Code Writes;rewrite storage_scan_shape at 2.
apply Yka7,Yka7,timed_frame_loop.
intros x t r At Run Good Cut Inv;pose proof(YP _ _ Code _ _ At)as C.
refine(checked_timed_frame lower Yi5 x P C(fun _=>false)YeNv
(Yka6 lower Yi5 x P C(Writes x At Inv))_
Yi5 _ x t r(reached_root _ _)Run Good Cut Inv).
- intros p Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Definition scan_rest:prog 64:=match YgL with Dec _ _ _ q=>q|_=>Skip end.
Example scan_rest_checked:
forallb(YaG YeOp YP3)(functions guestAst)=true/\excludes_site YeOp YP3 scan_rest=true/\
YeOp YgL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_dec:YgL=match YgL with Dec k sh e _=>Dec k sh e scan_rest|_=>Skip end.
Proof. reflexivity. Qed.
Theorem Yka9 {F} lower(initial s:state 64 F)P:
code initial=Yi ->reached QG.entry_call initial Yb3 s ->
(forall inner,reached Yb3 s YgL inner ->P(Yl inner) ->timed_frame lower YgL inner P YgL) ->
P(Yl s) ->forall inner,reached Yb3 s YgL inner ->lower<=clock inner ->P(Yl inner).
Proof.
intros Code Root Inner Start x At Cut;pose proof(YP _ _ Code _ _ Root)as C.
destruct scan_rest_checked as(Table&Rest&Mark).
refine(Yka0 lower YeOp(Yv7 YeNu)YP3 Yb3 s P Table _ C
(Yka5 lower Yb3 s P C)_ _ YgL x(proj1 checked_storage_scan_scopes)Start At Mark Cut).
- exact Yka4.
- intros p Mp inner t r Ai Run Good Cu Pin.
pose proof(YeOx initial inner p Code(Yn _ _ _ _ _ _ Root Ai)Mp)as Eq;subst p.
exact(Inner inner Ai Pin inner t r(reached_root _ _)Run Good Cu Pin).
- intros p y q u Mp Ai Step.
pose proof(YeOx initial y p Code(Yn _ _ _ _ _ _ Root Ai)Mp)as Eq;subst p.
rewrite scan_dec in Step;inversion Step;subst;exact Rest.
Qed.
End QdLx.

Module QdLy.
Import QcbE QTg QBg.
 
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

Import QaA QT4 QHB Qc8h Qbd QbR QeG Qc3r Qar Qjw Qaxe QA0 QhV QY QT Qah Q95 QU Qau QbG Qan QZ QI1 Qaj Qg6 QfH QxP Qb66 QCS Qc42 Qc3s Qc43 Qbo9 QboB Qc44 Qy4 Qbnl QQ QmF Qbb Qc4O Qai QdA Qbs Qaf QJ QaV Qac Qb9 QcbE QHo QgE Qjz Qn6 Qara Qeu Qay0 Qaa QaI QN Qaq Qas QG QAB Qaz Qvo Qc4A Qaxf Qaxt Qkj Qy6 QboA Qaxk Qc45 QbpE Qc47 QvW QtW Qc46 QxF Qc48 Qc8n QnM Qc8l Qc4R QrN QsX Qad Qcj QUn QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.


Import Qcuj QdLu QdLx.
Theorem site_cut_tail_at_items {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Carry X u) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb8 X u v ->Tables X u ->Tables X v ->Ydm u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YjIy cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yb3 scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->YfM owns lo bs arr buf a) ->
(forall inner x s X key slot,reached Yb3 scan YgL inner ->Inv inner ->
reached YgL inner Yi5 x ->Inv x ->reached Yi5 x(Yh guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->Ydm s bs tx buf arr msg owns X ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->
Yb5 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached Yb3 scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Yni s tx a) ->Inv t) ->
forall inner,reached Yb3 scan YgL inner ->lower<=clock inner ->Inv inner.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index y Ay Cy.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y5k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yzm u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnK u v msg E Sep).
- exact(conj(Yvj baseline u v tx wanted Obs(YGS u v tx wanted E))(YDj scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached Yb3 scan YgL inner ->Inv(Yl inner) ->
timed_frame lower YgL inner Inv YgL).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh4O initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(Yka8 lower inner Inv(YP _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Yv7,YeNt in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh4N scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct Qaxt.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhUi initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qaxf.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeP7 initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhUj initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhUg s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\YhY s outer key)by(exists outer;auto).
destruct(YhUe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc42.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YjIy cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YjIz cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcg initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvj baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YH6 scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhUf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc43.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YjIy cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YjIz cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhch initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvj baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YH6 scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl y)y(eq_sym(Id y))).
exact(Yka9 lower initial scan Inv(proj1 M)Root Calls(Frames scan _(Id scan)AtStart)y Ay Cy).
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

Theorem site_cut_stable_tail(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):
let Carry:=fun X u=>Yic u hp sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YWl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Carry X u) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yb3 scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached Yb3 scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Yni s tx a) ->Inv t) ->
forall inner,reached Yb3 scan YgL inner ->lower<=clock inner ->Inv inner.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(site_cut_tail_at_items lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YSt u v hp sources X E R)|split;[exact(YVE u v bs bo buf _ E P)|split;[exact(conj(Yhd0 scan u v bs tx sources E St)(YEP scan u v bs tx Mark(YLB u v bs tx E)))|]]].
split;[intro Seed;exact(Yh5h u v msg E(Hdr Seed))|split;[exact(conj(YjIx cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Ynh u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YLP u v bs tx buf arr E Q)|split;[exact(YpE u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgJC u v hp sources X R D B W)|split].
+refine(YhUU u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YEP scan u v bs tx Mark _).
exact(YiP4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))
(proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhcz scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh5k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhcn u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhV6 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf1e u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhV5 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yei u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YB in G.
rewrite(W _ _ y Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhUp initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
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

 

 

Import Qcn7 Qcn8 QcnC Qcd QY Qpf QbV Quw QTt QcbE QTg QBg.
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
Import QaA QT4 QHB Qc8h Qbd QbR QeG Qc3r Qar Qjw Qaxe QA0 QhV QY QT Qah Q95 QU Qau QbG Qan QZ QI1 Qaj Qg6 QfH QxP Qb66 QCS Qc42 Qc3s Qc43 Qbo9 QboB Qc44 Qy4 Qbnl QQ QmF Qbb Qc4O Qai QdA Qbs Qaf QJ QaV Qac Qb9 QcbE QHo QgE Qjz Qn6 Qara Qeu Qay0 Qaa QaI QN Qaq Qas QG QAB Qaz Qvo Qc4A Qaxf Qaxt Qkj Qy6 QboA Qaxk Qc45 QbpE Qc47 QvW QtW Qc46 QxF Qc48 Qc8n QnM Qc8l Qc4R QrN QsX Qad Qcj QUn QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui.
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
Import QcuM.
 
Theorem site_initialized_cut_tail(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YWl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
FLOOKUP(globals scan)YbA=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached Yb3 scan(Yh guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yh guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Ydm s bs tx buf arr msg owns X ->YWl cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Yni s tx addr) ->
YVd start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvi s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables(YgN s t X)t ->Ydm t bs tx buf arr msg owns(YgN s t X) ->
Yic t hp0 sources(YgN s t X) ->
YWl cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgN s t X)sources watched) ->
forall inner,reached Yb3 scan YgL inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(site_cut_stable_tail lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)YbA=Some(ValWord buf))by(rewrite(proj2(Yak _ _(proj1 builder_key_checks)Yb3 scan _ _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(proj1(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh27 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yc6(YE bs)arr).
set(extra:=fun b len=>(YdB sources b len \/YPO bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaR s bs)(block_rows++[YaF])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybe s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yhp s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->Yoj s hp bo bo bs r ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YU b len buf 64) /\Yav extra r/\Yav extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya7 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yx r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc6;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc6;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YQV s hu ix Ready c w Sg)as Up;left;unfold Yc6;lia. }
destruct(Yiy6 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(Yvi s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgJD s t hp0 sources X(YgN s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh1y t bs bo buf extra(YdB sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh25 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YB,Yc6;lia. }
assert(WyT:forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YB in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YB tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Yb8(YPO bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YUE t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YgN s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaR t bs)block_rows os0).
{ apply(Y3H s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh23);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybe t hpt r).
{ intros r I;apply(Yh24 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye0 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Ysz t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya7 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yx r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YEP scan s t bs tx Mark _).
exact(Yiy7 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X
(Yvi s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqQ scan t bs tx sources).
{ refine(Yhcy scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Ybz scan msg ->Yms t msg).
{ intro Seed.
refine(Yh31 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh5j s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcG bentry bs ->YcG t bs).
{ intro InitialIndex.
pose proof(YiyB input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvi s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(YgN s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvj baseline s t tx wanted Obs Observed)(YH6 scan s t _ _ tx Snap E Outer))).
Qed.
End QdLy.

Module QdLz.
Import QS3 Qfn Qkj Qas QBg.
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

Import QaA QHB Qboc QeG Qar QA0 QhV QT Qah QbG Qan QI1 Qaj Qg6 QfH QxP Qy4 QQ Qa8 QmF Qai Qaf QJ Qcb6 QTg QUn QHo Qaa QN Qaq QG QAB Qm1 Qaz Qvo Qaxt QvW QtW QxF QfP Qd0 QVU QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui Qcuj Q8n Qcmt.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.

Import QaV Qcmz Qcuj Qcug Qcd QY Qpf QbV Quw QTt QS3 Qfn Qkj Qas QBg.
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
Import QaA QHB Qboc QeG Qar QA0 QhV QT Qah QbG Qan QI1 Qaj Qg6 QfH QxP Qy4 QQ Qa8 QmF Qai Qaf QJ Qcb6 QTg QUn QHo Qaa QN Qaq QG QAB Qm1 Qaz Qvo Qaxt QvW QtW QxF QfP Qd0 QVU QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui Qcuj Q8n Qcmt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QcuM.
 
Import QnM Qcuj QdLy.
Theorem site_storage_loop(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let wanted:=scan_words start pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YWl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK baseline u tx wanted/\YkE scan u tx in
FLOOKUP(globals scan)YbA=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ybz scan msg ->
(forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya9 start w) ->
forall inner,reached Yb3 scan YgL inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Space.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as ToMid.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
destruct(YeOi start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)Yb3 scan _ _
(YP _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh33 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources
(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yixu cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YjIv cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End QdLz.

Module QdM0.
Import QS3 QTg QWy QUn QVU Qkj QBg.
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

Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QT QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QJ Qac QGv QAB QYu QHo QaR QN Qaq QG Qaz Qvo QvW QtW QxF QfP Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QY QaQ QaI QU Qad QVV QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui Qcuj Qcuk Q8n.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.

Import Qcuk Qcd QY Qpf QbV Quw QTt QS3 QTg QWy QUn QVU Qkj QBg.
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
Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QT QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QJ Qac QGv QAB QYu QHo QaR QN Qaq QG Qaz Qvo QvW QtW QxF QfP Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QY QaQ QaI QU Qad QVV QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui Qcuj Qcuk Q8n.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QcuM.
 
Import QnM Qcuj QdLz.
Theorem site_storage_from_accounts input ctxt s0 k sys scan ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->
reached(Yas)sys Yb3 scan ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let cut:=Ydz arr in
let wanted:=scan_words start pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkA u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydm u bs tx buf arr msg owns X/\Yic u hp0 sources X/\YlL u bs bo buf(YdB sources) /\(YqQ scan u bs tx sources/\mark_step scan u bs tx) /\(Ybz scan msg ->Yms u msg) /\YWl cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yod bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\Yby u msg) /\YmK scan u tx wanted/\YkE scan u tx in
FLOOKUP(globals scan)YbA=Some(ValWord buf) ->
forall reserve X,
YsF reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydm scan bs tx buf arr msg owns X ->
Yic scan hp0 sources X ->
Y7 scan bs tx msg fence first(fun b n=>owns b n \/YdB sources b n) ->
(forall p k,YdB sources p k ->w2n fence<=w2n p) ->
Y3W cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcG bentry bs ->YcG scan bs) ->
Yod bentry bs bo arr tx buf wlo scan ->
(forall a,YB tx 72 a ->memory scan a=memory bentry a) ->
Yby scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfM owns lo bs arr buf a) ->
Yix scan tx hp0 outer sources ->
Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybz scan msg ->
(forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya9 start w) ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->
(forall p k,watched p k ->X p k) ->
(forall item,Yg3 scan ws bs pl cut X item ->
YjIk scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->
forall inner,reached Yb3 scan YgL inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Inc Context.
pose proof(YiPE scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y4b scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yihi scan bs tx msg fence first bo buf dir owns(YdB sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhd1 scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Ybz scan msg ->Yms scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh5i scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YWl cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLB scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YGS scan scan tx wanted eq_refl)(YTT scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply YiPv;lia).
pose proof(site_storage_loop cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial
ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
exact Done.
Qed.
End QdM0.

Module QdM1.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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










Import QXX.






Import Qir Qah Qaf Qaa QIP QBU.











Import QWA QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL.






Import QEv QbA Qoi Qdf Qe9 Qhv QkI Qem QwD Qrx QFY QOP Qsl QDJ Qdr.

Import QDA.

Import QZ QbV QsF Qd5 QcB Qcd Qq8 Qfy QQU QQR QuM QBE QsX Qco QbO QYS QPE Qpv Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 Qbz Qw7 QWq Qee QYH QYI Qy6 QzK Qa5 QEJ Qcj QMj QlG QMF QUB QVM QAJ QfT QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU Qkj QBg QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QT QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QJ Qac QGv QAB QYu QHo QaR QN Qaq QG Qaz Qvo QvW QtW QxF QfP Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QY QaQ QaI QU Qad QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QTt QdE.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYJ QcuL QcuM QcuY Qcub QcuZ Qcuc Qcud Qcue Qcua Qcuf Qcug Qcuh Qcui Qcuj Qcuk Qcul QcnR QcnQ.

 
Import QnM Qcum QdLw QdM0.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>YdG(Ydz arr)item p k \/Q p k in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YsF reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydm u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
reached Ybo en YbN b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)YbA=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby b msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->
Yj8 b bs tx buf arr ->Ye0 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Ya9 start ws ->Ybz b msg ->
Yl b=Yl en ->
YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q) ->
YlK en dir ->YaC en ws item ->
Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yps en dir tx ->96<=w2n stop-w2n packet ->
Yrv tailfin en tx packet ->
YF2 item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YdC,first_head)=(None,mid) ->
reached YbN b Yb3 mid ->
let High:=YdG(Ydz arr)item in

Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgS pl bo a ->YfM owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len/\YSy arr buf tx packet msg c len) ->Yav Q item ->
(forall p k,seed p k ->forall c len,Q c len ->YU c len p k) ->
(forall c len,Q c len ->Ykq b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->
exists h0 outer sources,Yix mid tx h0 outer sources/\
Y7 mid bs tx msg fence first(fun b n=>owns b n \/YdB sources b n) /\
forall inner,reached Yb3 mid YgL inner ->lower<=clock inner ->
(exists X,Yic inner h0 sources X) /\YkE mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(Yka3 input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)
as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&
X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);
pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,YdB sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Yre tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)YbN b _ _(YP _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yei mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Ykq b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjIK bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=YdB sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Yre tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcA tailfin h0(Yx r) (Yau r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YPH mid bs tx msg fence first owns Q Src _ _).
- exact(YixJ mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yej mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdQ mid dir(Yqk Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(YEk mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixI b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixi b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Ylf input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YFn pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YFn pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->YfM owns lo bs arr buf a).
{ intros a J;refine(Yixk bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)YbA=Some(ValWord buf)).
{ rewrite(proj2(Yak _ _(proj1 builder_key_checks)YbN b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya9 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya7 mid top' top actual item(YaQ mid top' actual Rd')
(YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjJ5 mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjIH;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End QdM1.

Module QdM2.
Import QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 QYJ QcnP QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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









Import QXX.






Import Qir Qah QBU.











Import QWA QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL.






Import QEv QbA Qdf Qe9 Qhv QkI Qem QwD Qrx QFY.







Import QbV QsF Qd5 QcB Qcd Qq8 Qfy QQU QQR QuM QBE QsX QYS QPE Qpv Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 Qbz QWq Qee QYH QYI Qy6 QzK Qa5 QEJ Qcj.

Import QMF QUB QVM QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU.

Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QGv QAB QYu QHo QaR QG Qaz Qvo QvW QtW QxF Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QaQ QaI QU Qad QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QdE QN QT Qaf QJ Qbu QbX QaO QaT Qqu Qco QbO Qay Qap Qaa Qac QdT Qdb QzS QeW QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 QOn Qrx QVK QWZ Qd7 Qem QcL.

Import QEv QbA QwD Qe9 QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QdE QW7 Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa Qac Qb30 QiC Qyk QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QzS QeW QUk QPR QcpI Qd36 Qd3P Qcan QMg QZO QM3 QL4 QaR Qd3Q.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QvW QtW QxF QnM QhV QdM1.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal sys ->reached Yal sys Ybo en ->
reached Ybo en YbN b ->Yl b=Yl en ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard YdC,first_head)=(None,z) ->lower<=clock z ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbP sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yas out ->reached Yas out Ybo en ->
YjQH packet sys out en b bs pl rows n bo arr) ->
YdV start en bs arr ->
reached YbN b Yb3 z ->
exists tx msg fence first h0 outer sources,Yix z tx h0 outer sources/\
(exists owns,Y7 z bs tx msg fence first owns) /\
forall inner,reached Yb3 z YgL inner ->lower<=clock inner ->
(exists X,Yic inner h0 sources X) /\YkE z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YRO start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivP start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbU b hp ws item)by(change(YbU(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&
ArrFloor&Warm&
Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&
Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&
Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaE _ _ _ _ ToEn);pose proof(YaE _ _ _ _ Build);pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Yivf start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivg ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YWG _ _ _ Code Route key J).
exact(YWG _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yix5 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir&DirFrame).
destruct(Yivh start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)YbA=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)YbA=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Yix1 sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yix6 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yrv tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Yiei tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yei b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivo sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(Yix2 sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin&Transfer).
pose proof(Yf1G sys b
(YCo sys en b AcOrigin(YFQ en b Frame))Origin Pair0)as Pair.
destruct(Yix7 sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdQ b dir(YiJ c l))by(intros c l[]).
assert(Limit0:YdQ b dir(Yqk Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YEk b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:Yby b msg).
{ pose proof(YAg en b dir(w2n tx)Frame(proj1 Limits))
as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH8 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Yre b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaC en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(YqH en b w0 i0 Live(f_equal(@Yy _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:YaC b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YigQ item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Yixg sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgS pl bo a ->YfM region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfM;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YZR sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdM2.

Module QdM3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition scan_mark(p:prog 64):bool:=match p with
|Dec key _ e _=>if bool_decide(key=strlit "icap")then match e with panLang.Load _(Op _(Var Local o::_)) =>bool_decide(o=strlit "inner")|_=>false end else false|_=>false end.
Example YkaA:
forallb(YaG scan_mark Yxf)(functions guestAst)=true/\
excludes_site scan_mark Yxf YdC=true/\
True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example scan_merge_cut:
forallb(cut_entry merge_mark scan_mark Yxf)(functions guestAst)=true/\
Ye7 merge_mark scan_mark Yxf Yal=true/\
Ye7 merge_mark scan_mark Yxf YgL=false/\
YeZ merge_mark Yal=[Ybo;Ybo;Ybo;Ybo].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq YbN q/\excludes_site scan_mark Yxf q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example scan_marked:scan_mark YgL=true.
Proof. reflexivity. Qed.
Example scan_loop_split:exists g1 g2 g3,Yh guestFn_update_builder_from_tx=
Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq(While outer_guard YdC) (Dec(strlit "outer")One Ye85 Ys2))))).
Proof.
do 3 eexists;change(Yh guestFn_update_builder_from_tx)with YpV;rewrite builder_entry_shape;unfold Ye89;
rewrite account_scan_shape;unfold Ye87;rewrite storage_tail_shape;reflexivity.
Qed.
Example scan_site_marks:merge_mark Ybo=true/\scan_mark Ybo=false/\scan_mark YbN=false.
Proof. repeat split;reflexivity. Qed.
Example scan_loop_scope:excludes_site scan_mark Yxf(While outer_guard YdC)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma none_code {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque YgL Ys2 YdC excludes_site.
Lemma YkaB {F}(s u:state 64 F)p:code s=Yi ->excludes_site scan_mark Yxf p=true ->reached p s YgL u ->False.
Proof. intros C E R;pose proof(YaT _ _(proj1 YkaA)p s _ u C E R)as Bad;rewrite scan_marked in Bad;discriminate Bad. Qed.
Local Ltac Yh0 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZR _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkaC {F}(sys st:state 64 F):
code sys=Yi ->reached Yal sys YgL st ->
exists inc b first z,reached Yal sys Ybo inc/\reached Ybo inc YbN b/\
Yl b=Yl inc/\reached YbN b(While outer_guard YdC)first/\Yl first=Yl b/\
evaluate(While outer_guard YdC,first)=(None,z) /\reached YbN b Yb3 z/\reached Yb3 z YgL st.
Proof.
intros C R;destruct scan_merge_cut as(Closed&Root&Bad&Only);destruct scan_site_marks as(_&N1&N2).
destruct(Yfm _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc5 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybo)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YP _ _ C _ _ Seen)as Ci.
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YgL=Ybo)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybo inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybo inc YbN b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaB t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YUu _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YgL=YbN)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbN b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yh0 In4 Enter2. Yh0 In4 Enter2. Yh0 In4 Enter2. Yh0 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkaB _ _ _ Cf scan_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdM3.

Module Q9D.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YkaD(v:panSem.v 64):One=shape_of v ->exists w,v=ValWord w.
Proof. destruct v as[[w]| |];[eexists;reflexivity|discriminate|discriminate]. Qed.
Lemma YkaE {F}(s t:state 64 F)a b v:evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct[a;b;v])),t) ->exists w,v=ValWord w.
Proof.
intro E;change(evaluate(Seq(If Ybkf Ybkg Skip)Ybkb,s)=(Some(panSem.Return(panSem.RStruct[a;b;v])),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ybkf)as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
change(match(if negb(bool_decide(w=n2w 0))then evaluate(Ybkg,s)else evaluate(Skip,s))with(None,u)=>evaluate(Ybkb,u)|r=>r end=(Some(panSem.Return(panSem.RStruct[a;b;v])),t))in E||idtac.
assert(C:evaluate(Ybkg,s)=(Some(panSem.Return empty_item),empty_locals s))by(rewrite evaluate_eqn;reflexivity).
assert(K:evaluate(Skip,s)=(None,s))by(rewrite evaluate_eqn;reflexivity).
assert(Q:evaluate(Ybkb,s)=(Some(panSem.Return(panSem.RStruct[a;b;v])),t) \/panSem.RStruct[a;b;v]=empty_item).
{ rewrite ?C,?K in E;destruct(_:bool)in E;[|left;exact E];right;exact(eq_sym(f_equal(fun z=>match fst z with Some(panSem.Return q)=>q|_=>empty_item end)E)). }
destruct Q as[R|Z];[|unfold empty_item in Z;injection Z as _ _ ->;eexists;reflexivity].
destruct(YdHe _ _ _ _ _ _ _ R)as(v1&u1&_&_&R1&_).
destruct(YdHe _ _ _ _ _ _ _ R1)as(v2&u2&_&_&R2&_).
destruct(YdHe _ _ _ _ _ _ _ R2)as(v3&u3&_&_&R3&_).
destruct(YdHe _ _ _ _ _ _ _ R3)as(v4&u4&_&Sh&R4&_).
destruct(YkaD v4 Sh)as(w4& ->).
rewrite evaluate_eqn in R4;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R4.
rewrite !FLOOKUP_UPDATE in R4;cbn in R4;destruct(_<=?_)in R4;[injection R4 as _ _ E4 _|discriminate R4].
exists w4;symmetry;exact E4.
Qed.
 
Lemma YkaF(initial z st:S)bs tx msg fence first owns h0 outer sources X:
mapped initial ->mapped st ->reached QG.entry_call initial Yb3 z ->reached Yb3 z YgL st ->
Y7 z bs tx msg fence first owns ->Yix z tx h0 outer sources ->
Yic st h0 sources X ->YkE z st tx ->
Ye7n st(strlit "inner")inner_limit.
Proof.
intros M Ms Root At Tabs Dir Rows Snap.
destruct(YeOv Yb3 initial z st storage_outer_scan_scope(proj1 M)Root At)
as(y&en&done_&a&ptr0&_&_&Item&_&Ptr&_).
destruct(YkaE en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkZa initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(r&I&Ad&Wd).
pose proof(proj1(Rows r I Wd))as Rdy.
refine(YkZP st(strlit "inner")ptr inner_limit _ Ptr);rewrite<-Ad.
refine(YkZQ st(Yx r) (YDJ(table_stride r))inner_limit(YkZb _ _) (YkZO st h0 r Ms Rdy)).
exact(proj1(proj2(proj2 Rdy))).
Qed.
Theorem YkaG input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yk0Y start lower ->
forall sys st,reached QG.entry_call start Yal sys ->reached Yal sys YgL st ->lower+1<=clock st ->
Ye7n st(strlit "inner")inner_limit.
Proof.
intros D start U P Scans sys st Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YkaC sys st(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z&Route&Build&Frame&Visit&Entry&Loop&Tail&Scan).
assert(Tz:lower+1<=clock z)by(pose proof(YaE _ _ _ _ Scan);lia).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YEH input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdV start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YRO start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj61 start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQN out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)
as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(builder_directory out input ctxt s0 k sys inc b fh z bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YjQN out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected
(YjQM out sys inc b bs pl rows n bo arr Frame Work)). }
destruct(All st Scan Time)as((X&Rows) &Snap).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Route(Yn _ _ _ _ _ _ Build Tail)))as Rz.
exact(YkaF start z st bs tx msg fence first owns h0 outer sources X M(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rz Scan))Rz Scan Tabs Dir Rows Snap).
Qed.
End Q9D.

Module QB5.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcV Qa5W Qa5Y QBB Qa3I Qa5Z Qa5X QbS Qa0Y Qc9 Qav QT QN QQ Qat QfU Qa1Y Qa0X QbW Qom QJ QdLE.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition decoder_row:N:=688454782106515.
Example decoder_row_checked:YdJ(YaX capped_prices) (snd Ylq)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=8612008928130364014798.
Example capped_decoder_checked:YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaX decoder_from_row YasU decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3m F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y9Y F(strlit "_decode_witness_node") (YasU(decoder_from_row decoder_row))).
{ apply(YasX _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasV F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yaf7 _ _ _(capped_prices_sound F) (YafF _ _ _(capped_prices_sound F)Node)Yaez _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.

 
Definition YkaH d f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some d else YaX capped_prices f.
Definition YkaI d:=YdJ(YkaH d) (Yh guestFn_mpt_from_witness).
Definition YUh:N:=8612008928130364014904.
Example capped_from_checked:YkaI capped_decoder_price=Some YUh.
Proof. vm_compute;reflexivity. Qed.
Lemma YkaJ:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkaK {F} root(start:state 64 F)d:Yb2 root start(Yh guestFn_decode_witness_to_mpt)d ->
YiY root start(YkaH d).
Proof.
intros D f ps p sh m L C;unfold YkaH in C;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f;rewrite YkaJ in L;injection L as _<- _;injection C as<-;exact D.
- apply Yfi;exact(capped_prices_sound F f ps p sh m L C).
Qed.
Theorem YkaL {F} root(start:state 64 F)d n:YkaI d=Some n ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)d ->
Yb2 root start(Yh guestFn_mpt_from_witness)n.
Proof.
intros Q D;exact(YNN root start _ _(YkaK root start d D)_ _(YSR _)Q).
Qed.
End QB5.

Module QdM4.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Quc QaX Qbe QsB QQB QbW QbK QAQ QbS Qat Qc2 QGA QBB QiN QaF8 Qa50.

Import QbW QB5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Definition YkaM start dec cut:=(Yauy|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",start))
|+ (strlit "decode_witness_to_mpt",dec) |+ (strlit "htab_truncate",cut).
Definition round_table start dec cut:=List.fold_left YOW Ybqb(YkaM start dec cut).
Definition round_quote start dec cut:=YdJ(YaX(round_table start dec cut))YV.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yauy Yaa7.


End Round.
 
Lemma YkaN {F}:@Ycm F YI(Yh guestFn_fq12_inv)Qa6D.Yazw.
Proof. intros s r t k M E NT W;exact(QaJM.YcAK s t r k M E NT W). Qed.


 




Definition YkaO:=145478059603134880673744968165705871152064546878861753790083257517.
End QdM4.

Module QdM5.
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


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition loc x:exp 64:=Var Local(strlit x).
Definition num n:exp 64:=panLang.Const(n2w n).
Definition YkaP:=Cmp asm.Equal(loc "again") (num 1).
Definition YkaQ:=Seq(Assign Local(strlit "qhat") (Op asm.Sub[loc "qhat";num 1]))
(Seq(Assign Local(strlit "rhat") (Op asm.Add[loc "rhat";loc "vtop"])) (Assign Local(strlit "again") (num 1))).
Definition YkaR:=Cmp asm.Lower(Op asm.Or[panLang.Shift ast.Lsl(loc "rhat") (num 32);loc "ujn2"]) (Panop Mul[loc "qhat";loc "vsec"]).
Definition YkaS:=Seq(Assign Local(strlit "again") (num 0)) (If(Cmp asm.Lower(loc "rhat") (num 4294967296)) (If YkaR YkaQ panLang.Skip)panLang.Skip).
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Local Transparent Yi.


Local Opaque Yi.
Section Trial.
Variable F:Type.
Definition YkaT:N:=Eval vm_compute in match price(fun _ _=>None) (fun _ _=>None)0 YkaS[]with Some r=>rc r|None=>0 end.
Lemma YkaU(s:state 64 F)r t k:mapped s ->evaluate(YkaS,s)=(r,t) ->r<>Some TimeOut ->source_work YI YkaS s=Some k ->k<=YkaT/\r<>Some panSem.Continue.
Proof.
intros M E Nt W;destruct(price(fun _ _=>None) (fun _ _=>None)0 YkaS[])as[o|]eqn:Q;[|vm_compute in Q;discriminate Q].
replace YkaT with(rc o)by(vm_compute in Q;injection Q as<-;reflexivity).
assert(H:meets F o r t k)by(refine(price_sound(fun _ _=>None) (fun _ _=>None)0 F _ _ YkaS s[]o M(knows_none F s)Q r t k E Nt W);intros ? ? ? H;discriminate H).
destruct H as[Le H];split;[exact Le|intros ->;exact H].
Qed.
Definition digit(s:state 64 F) (q:word 64):=FLOOKUP(locals s) (strlit "qhat")=Some(ValWord q).
Lemma paid_eq n j k:YjB n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac step_in E:=rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
Lemma lowered(s t:state 64 F):evaluate(YkaQ,s)=(None,t) ->exists q,digit s q/\digit t(q-n2w 1)%w.
Proof.
intro E;unfold YkaQ in E;step_in E.
destruct(evaluate(Assign _ _ _,s))as[o u]eqn:A;destruct o;[discriminate E|].
step_in A;cbn[loc num eval extra.OPT_MMAP]in A;unfold digit;destruct(FLOOKUP(locals s) (strlit "qhat"))as[[[q]|?|? ?]|];try discriminate A.
cbn[wordLang.word_op ValWord option_map]in A;exists q;split;[reflexivity|].
pose proof(fun Fr=>Ybk(strlit "qhat")_ Fr u t None E Logic.I)as K;rewrite K by(vm_compute;reflexivity);clear K E.
cbn in A;destruct(is_valid_value _ _ _ _);[|discriminate A];injection A as<-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
Qed.
Lemma kept_zero(s t:state 64 F):FLOOKUP(locals s) (strlit "again")=Some(ValWord(n2w 0)) ->evaluate(If(Cmp asm.Lower(loc "rhat") (num 4294967296)) (If YkaR YkaQ panLang.Skip)panLang.Skip,s)=(None,t) ->
FLOOKUP(locals t) (strlit "again")=Some(ValWord(n2w 0)) \/exists q,0<w2n q/\digit s q/\digit t(q-n2w 1)%w.
Proof.
intros Z E;step_in E;destruct(eval s _)as[[[c]|?|? ?]|];try discriminate E;destruct(negb _);[|step_in E;injection E as<-;left;exact Z].
step_in E;destruct(eval s YkaR)as[v|]eqn:V;[|discriminate E];destruct v as[[d]|?|? ?];try discriminate E.
destruct(negb _)eqn:D;[|step_in E;injection E as<-;left;exact Z].
destruct(lowered s t E)as(q&Q1&Q2);right;exists q;split;[|split;assumption].
destruct(N.eq_dec(w2n q)0)as[Z0|];[exfalso|lia];apply w2n_eq_0 in Z0;subst q.
unfold YkaR in V;cbn[loc num eval extra.OPT_MMAP]in V;unfold digit in Q1;rewrite Q1 in V.
destruct(FLOOKUP(locals s) (strlit "vsec"))as[[[y]|?|? ?]|];destruct(FLOOKUP(locals s) (strlit "rhat"))as[[[x]|?|? ?]|];try discriminate V;
destruct(FLOOKUP(locals s) (strlit "ujn2"))as[[[z]|?|? ?]|];cbn in V;
try discriminate V.
all:injection V as<-;apply negb_true_iff in D;revert D;replace(n2w 0*y)%w with(n2w 0:word 64)by(apply word_eq_w2n;unfold word_mul;rewrite w2n_n2w;reflexivity).
all:rewrite Bool.orb_true_r;cbn[negb];rewrite(proj2(bool_decide_spec _)eq_refl);discriminate.
Qed.
Definition YkaV(s:state 64 F)n:=forall q,digit s q ->w2n q<=n.
Lemma YkaW(s t:state 64 F)n:YkaV s n ->evaluate(YkaS,s)=(None,t) ->
FLOOKUP(locals t) (strlit "again")=Some(ValWord(n2w 0)) \/0<n/\YkaV t(n-1).
Proof.
intros Low E;unfold YkaS in E;step_in E;destruct(evaluate(Assign _ _ _,s))as[o u]eqn:A;destruct o;[discriminate E|].
step_in A;cbn[num eval]in A;destruct(is_valid_value _ _ _ _);[|discriminate A];injection A as<-.
assert(Za:FLOOKUP(locals(set_kvar Local(strlit "again") (ValWord(n2w 0))s)) (strlit "again")=Some(ValWord(n2w 0))).
{ cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
destruct(kept_zero _ t Za E)as[Z|(q&P&D1&D2)];[left;exact Z|right].
assert(Q:digit s q).
{ unfold digit in D1|-*;cbn[set_kvar set_var set_locals locals]in D1;rewrite FLOOKUP_UPDATE in D1;destruct(decide _)as[B|_];[vm_compute in B;discriminate B|exact D1]. }
pose proof(Low q Q);split;[lia|];intros q' Q';unfold digit in D2,Q';rewrite D2 in Q';injection Q' as<-;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Definition YkaX:=YI(While YkaP YkaS)+YkaT.
Lemma YkaY n:forall s:state 64 F,mapped s ->YkaV s(N.of_nat n) ->forall r t k,evaluate(While YkaP YkaS,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(While YkaP YkaS)s=Some k ->k<=YkaX*(N.of_nat n+2).
Proof.
set(c:=YI(While YkaP YkaS)).
assert(Cs:c<=YkaX)by(unfold YkaX;fold c;lia).
assert(Z:forall s:state 64 F,FLOOKUP(locals s) (strlit "again")=Some(ValWord(n2w 0)) ->forall k,source_work YI(While YkaP YkaS)s=Some k ->k<=YkaX).
{ intros s Q k W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;fold c in W.
replace(eval s YkaP)with(Some(ValWord(n2w 0:word 64)))in W;[|cbn[YkaP loc num eval];rewrite Q;reflexivity].
cbn[ValWord]in W;rewrite(proj2(bool_decide_spec _)eq_refl)in W;cbn[negb andb]in W;pay W;lia. }
induction n as[|n IH];intros s M Low r t k E Nt W.
all:rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;fold c in W;step_in E.
all:destruct(eval s YkaP)as[[[w]|?|? ?]|];try(injection E as<- <-;pay W;lia).
all:destruct(negb(bool_decide _));cbn[andb]in W;[|pay W;lia];destruct(clock s=?0);[injection E as<- <-;contradiction|];cbn[negb andb]in W.
all:destruct(evaluate(YkaS,dec_clock s))as[o u]eqn:B;rewrite<-Ybb in W;destruct(YaN YI YkaS(dec_clock s))as[j J];rewrite J in W.
all:assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
all:destruct(YkaU(dec_clock s)o u j(M:mapped(dec_clock s))B No J)as[Lj Nc];assert(Bd:c+j<=YkaX)by(unfold YkaX;fold c;lia).
all:destruct o as[o|].
1,3:destruct o;cbn[Yli]in W;try contradiction;try solve[pay W;nia].
all:cbn[Yli]in W;destruct(YaN YI(While YkaP YkaS)u)as[h Hh];rewrite Hh in W;pay W.
all:destruct(YkaW(dec_clock s)u _ Low B)as[Zu|[P Lu]];[pose proof(Z u Zu h Hh);nia|].
- lia.
- pose proof(IH u(YQ _ _ _ _ B(M:mapped(dec_clock s)))ltac:(intros q Q;pose proof(Lu q Q);lia)r t h E Nt Hh);nia.
Qed.
Definition YkaZ:N:=Eval vm_compute in YkaX*(wrap+2).
Theorem Ykaa:@Ycm F YI(While YkaP YkaS)YkaZ.
Proof.
intros s r t k M E Nt W;change YkaZ with(YkaX*(wrap+2)).
rewrite<-(N2Nat.id wrap);refine(YkaY _ s M _ r t k E Nt W);rewrite N2Nat.id;intros q _;pose proof(Ymu q);lia.
Qed.
End Trial.
End QdM5.

Module Qpw.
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


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL QdM5.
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
End Qpw.

Module QdM6.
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


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL.

Open Scope N_scope.
Import QcV Qa5U QdM5 Qpw.
Local Opaque evaluate source_work.

 
Definition Ykab:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)];
Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,1024);top];Sink 2 "pre_modexp"].
Definition Ykac:N:=936560519605966617513844802922776552058454558.
Definition Ykad:state2:=List.fold_left(take trial_text)Ykab(YKN,[]).
Example modexp_checked:YaX(fst Ykad) (strlit "pre_modexp")=Some Ykac.
Proof. vm_compute;reflexivity. Qed.


Local Opaque Yi YKN YaX.
End QdM6.

Module QdM7.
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


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL.

Open Scope N_scope.
Import QcV Qa5U QdM5 Qpw.
Local Opaque evaluate source_work.

 










Lemma Ydvg:FLOOKUP Yi(strlit "pre_alt_bn128_mul")=Some([],(Yh guestFn_pre_alt_bn128_mul,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YKN YaX.
End QdM7.

Module QSZ.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Quc QaX Qbe QsB QQB QbW QbK QAQ QbS Qat Qc2 QGA QBB QiN QaF8 Qa50.

Import QB5 QhI QkL Qa5U Qa2j Qqt QbW QdM4 QdM6 QdM7.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QoW Qwf QbS Q3N Qw9 Qqt QHD QkJ.
Import QxA Qzh QdLB IRBackCapDecoderItems QdLD.
Import Qa2j Q7k QUJ QcV QdLE QdLQ QdL9 QdLM.
Open Scope N_scope.

 
Local Opaque evaluate Yi source_work.

 
Definition Yve(f:string) (n:N):mlstring*N:=(strlit f,n).
Definition Ykae(m:Yox) (a:mlstring*N):Yox:=m|+a.
Definition entry_ok(m:Yox) (a:mlstring*N):bool:=match FLOOKUP Yi(fst a)with
|Some(args,(p,_))=>match traversal_quote(fst a)args(YaX m)p with Some k=>k<=?snd a|None=>false end|None=>false end.
Fixpoint list_ok(m:Yox) (l:list(mlstring*N)):bool:=match l with[]=>true|a::r=>andb(entry_ok m a) (list_ok(Ykae m a)r)end.
Definition Ykaf:Yox:=Yauy|+ (strlit "trie_lookup",trie_lookup_price) |+ (strlit "u256_div",YkQm) |+ (strlit "u256_divmod",YkQl) |+ (strlit "taylor_exponential",YkTR)
|+ (strlit "memeq",YkPZ) |+ (strlit "htab_find_leaf",167189148973) |+ (strlit "htab_set",YkRI) |+ (strlit "rlp_item_header",header_cost) |+ (strlit "rlp_item",item_cost) |+ (strlit "rlp_list_count",count_steps Yi7)
|+ (strlit "rlp_item_total_unchecked",slot_cost) |+ (strlit "rlp_list_to_slices",slices_cost).
Definition Ykag:list(mlstring*N):=[
Yve "u256_div" 4380867041933;
Yve "op_div" 8206776867868;
Yve "u256_sdiv" 4380867042205;
Yve "op_sdiv" 8206776868140;
Yve "u256_mod" 4380867041933;
Yve "op_mod" 8206776867868;
Yve "u256_smod" 4380867042202;
Yve "op_smod" 8206776868137;
Yve "u256_addmod" 43556142965880123371144357138776065449586;
Yve "op_addmod" 43556142965880123371144357142601975275556;
Yve "u256_mulmod" 87112285931760246742288714273171263858930;
Yve "op_mulmod" 87112285931760246742288714276997173684900;
Yve "htab_has" 1255862677188;
Yve "is_warm_address" 1255862677196;
Yve "access_gas_cost" 1255862677207;
Yve "warm_address" 51638118288557;
Yve "warm_after_charge" 51638118288566;
Yve "htab_get" 1255862677210;
Yve "record_pre_state_read" 51638118288557;
Yve "ws_account_leaf" 1087449530872217556913658298682;
Yve "_rlp_validate_items_body" 41947896023615520373664;
Yve "rlp_validate_items" 41947896023615520373693;
Yve "rlp_item_total" 41947896023615520374715;
Yve "rlp_decode_fully" 161745781229418;
Yve "decode_account_from_leaf" 1143699139850593075372;
Yve "ws_get_account_optional" 1087449532015916696764251374159;
Yve "get_pre_state_account_optional" 1087449532015916801296350628503;
Yve "get_account_optional" 1087449532015916854190331594287;
Yve "get_account" 1087449532015916854190331594419;
Yve "op_balance" 1087449532015916910910222386404;
Yve "nodedb_lookup" 1255862677235;
Yve "ws_get_code" 2344536205448;
Yve "get_code" 65234873027958;
Yve "ext_code_of" 1087449532015916919425204622387;
Yve "op_extcodesize" 1087449532015916976145095414381;
Yve "op_extcodecopy" 1087449532015916983916474748463;
Yve "op_extcodehash" 1087449533214955280802556342750].
Definition second_prices:list(mlstring*N):=[
Yve "op_selfbalance" 1087449532015916858016241420294;
Yve "calculate_blob_gas_price" 80812733192315593074064617128665;
Yve "op_blobbasefee" 80812733192315593077890526954543;
Yve "is_warm_storage_key" 8907682328489;
Yve "warm_storage_key" 59289937939850;
Yve "stor_lookup" 2511725354439;
Yve "ws_storage_root_of" 1087449532015916696764251374173;
Yve "_decode_step" 688454782106479;
Yve "_resolve_step" 163001643906831;
Yve "jset" 56719890791569;
Yve "set_storage" 1087449532015916968885975855206;
Yve "get_transient_storage" 8907682328525;
Yve "op_tload" 12733592155142;
Yve "htab_del" 1255862677366;
Yve "jdel" 6337635180394;
Yve "set_transient_storage" 70709345623389;
Yve "op_tstore" 70709345624249;
Yve "is_account_alive" 1087449532015916859291544695462;
Yve "ws_account_has_storage" 1087449532015916697852924902368;
Yve "account_has_storage" 1087449532015916752002768545397;
Yve "account_deployable" 2174899064031833607281773668033;
Yve "set_account" 56719890791579;
Yve "destroy_storage" 1093706311323789467832126087725211;
Yve "destroy_account" 1093706311323789467888845978516799;
Yve "modify_state_commit" 1093706311323789467950667082409548;
Yve "increment_nonce" 1094793760855805384808683323829720;
Yve "mark_account_created" 51638118288557;
Yve "move_ether" 2189587521711610769617366647659649;
Yve "fn_mul" 87112285931760246742288714273171263858938;
Yve "calculate_delegation_cost" 1087449532015916924506977125385;
Yve "op_selfdestruct" 2192849870307658520312400049863594;
Yve "set_code" 1095881210386677601610516352190547;
Yve "create_finish" 1095881210386677601614342262016481;
Yve "htab_union_into" 952555152518169138808732485776159;
Yve "incorporate_child_on_success" 1023130731924013792716757759062699;
Yve "frame_epilogue" 675953420154443502297263307571].
Definition YhmR:=List.fold_left Ykae Ykag Ykaf.
Definition Ykah:=List.fold_left Ykae second_prices YhmR.
Example Ykai:list_ok Ykaf Ykag=true.
Proof. vm_compute;reflexivity. Qed.
Example second_checked:list_ok YhmR second_prices=true.
Proof. vm_compute;reflexivity. Qed.
Example seed_shapes:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])) /\
FLOOKUP Yi(strlit "u256_div")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_div,Comb[One;One;One;One])) /\
option_map(fun a=>fst(snd a)) (FLOOKUP Yi(strlit "u256_divmod"))=Some(Yh guestFn_u256_divmod) /\
option_map(fun a=>fst(snd a)) (FLOOKUP Yi(strlit "taylor_exponential"))=Some(Yh guestFn_taylor_exponential).
Proof. repeat split;vm_compute;reflexivity. Qed.
Section Sound.
Variable F:Type.
Local Opaque YaX traversal_quote Yauy Ykaf Ykag second_prices.
Lemma Ykaj l m:list_ok m l=true ->@Yds F(YaX m) ->@Yds F(YaX(List.fold_left Ykae l m)).
Proof.
revert m;induction l as[|[f n]r IH];intros m Q E;[exact E|];cbn[list_ok List.fold_left]in Q|-*;apply andb_true_iff in Q as[Q R];apply(IH _ R).
unfold entry_ok in Q;cbn[fst snd]in Q;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(traversal_quote f ps _ p)as[k|]eqn:T;[|discriminate Q];apply N.leb_le in Q.
refine(YmM m f ps p sh n E D _);intros s x t j M V Nt W.
exact(N.le_trans _ _ _(YaKJ _ _ _ _ _ _ E D T s x t j M V Nt W)Q).
Qed.
Local Transparent Ykaf.
Lemma Ykak m f p n:@Yds F(YaX m) ->option_map(fun a=>fst(snd a)) (FLOOKUP Yi f)=Some p ->@Ycm F YI p n ->@Yds F(YaX(m|+ (f,n))).
Proof. intros E D P;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:Q;[|discriminate D];cbn[option_map fst snd]in D;injection D as ->;exact(YmM m f ps p sh n E Q P). Qed.
Lemma Ykal:@Yds F(YaX Ykaf).
Proof.
destruct seed_shapes as(D1&D2&D3&D4);unfold Ykaf.
refine(YmM _ _ _ _ _ _ _ slices_lookup(slices_price F)).
refine(YmM _ _ _ _ _ _ _ slot_lookup(YkRc F)).
refine(YmM _ _ _ _ _ _ _ count_lookup(count_price F)).
refine(YmM _ _ _ _ _ _ _ item_lookup(item_price F)).
refine(YmM _ _ _ _ _ _ _ header_lookup(header_price F)).
refine(YmM _ _ _ _ _ _ _ YkRg YkRK).
refine(YmM _ _ _ _ _ _ _ leaf_lookup(YkRf F)).
refine(YmM _ _ _ _ _ _ _ YkPY Ya57).
refine(Ykak _ _ _ _ _ D4(YkTS F)).
refine(Ykak _ _ _ _ _ D3(word_work F)).
refine(YmM _ _ _ _ _ _ _ D2(YkQn F)).
refine(YmM _ _ _ _ _ _ _ D1(trie_lookup_work F)).
exact Yauz.
Qed.
Theorem Ykam:@Yds F(YaX Ykah).
Proof. exact(Ykaj _ _ second_checked(Ykaj _ _ Ykai Ykal)). Qed.
End Sound.
End QSZ.

Module QK9.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Quc QaX Qbe QsB QQB QbW QbK QAQ QbS Qat Qc2 QGA QBB QiN QaF8 Qa50.

Import QB5 QhI QkL Qa5U Qa2j Qqt QbW QdM4 QSZ.

Open Scope N_scope.


 
Definition Ykan:list mlstring:=List.map strlit["trie_lookup";"htab_set";"htab_find_leaf";"rlp_item_header";"rlp_item";"rlp_list_count";"rlp_item_total_unchecked";"rlp_list_to_slices";"memeq";"u256_div";"u256_divmod";"taylor_exponential";"op_div";"u256_sdiv";"op_sdiv";"u256_mod";"op_mod";"u256_smod";"op_smod";"u256_addmod";"op_addmod";"u256_mulmod";"op_mulmod";"htab_has";"is_warm_address";"access_gas_cost";"warm_address";"warm_after_charge";"htab_get";"record_pre_state_read";"ws_account_leaf";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_decode_fully";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"op_balance";"nodedb_lookup";"ws_get_code";"get_code";"ext_code_of";"op_extcodesize";"op_extcodecopy";"op_extcodehash";"op_selfbalance";"calculate_blob_gas_price";"op_blobbasefee";"is_warm_storage_key";"warm_storage_key";"stor_lookup";"ws_storage_root_of";"_decode_step";"_resolve_step";"jset";"set_storage";"get_transient_storage";"op_tload";"htab_del";"jdel";"set_transient_storage";"op_tstore";"is_account_alive";"ws_account_has_storage";"account_has_storage";"account_deployable";"set_account";"destroy_storage";"destroy_account";"modify_state_commit";"increment_nonce";"mark_account_created";"move_ether";"fn_mul";"calculate_delegation_cost";"op_selfdestruct";"set_code";"create_finish";"htab_union_into";"incorporate_child_on_success";"frame_epilogue"].
Definition Ykao(m:Yox) (f:mlstring):Yox:=match YaX Ykah f with Some n=>m|+ (f,n)|None=>m end.
Definition Ykap:Yox:=List.fold_left Ykao Ykan YKN.
Definition Ykaq(L:list(mlstring*N)):Yox:=List.fold_right(fun a m=>m|+a)Ykap L.









Definition YNL {F} (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yi(fst a)=Some(ps,(p,sh)) ->@Ycm F YI p(snd a).
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Section Start.
Context {F:Type}.
Local Opaque YKN YaX Ykah Ykan.
Lemma YIE m f n:@Yds F(YaX m) ->@YNL F(f,n) ->@Yds F(YaX(m|+ (f,n))).
Proof. intros E P;exact(IRBackCapDecoderItems.set_price F m f n E P). Qed.
Lemma Ykar:@Yds F(YaX Ykap).
Proof.
unfold Ykap;generalize Ykan as l;assert(E:@Yds F(YaX YKN))by exact YarT.
revert E;generalize YKN as m;intros m E l;revert m E;induction l as[|f r IH];intros m E;[exact E|apply IH].
unfold Ykao;destruct(YaX Ykah f)as[n|]eqn:Q;[|exact E].
refine(YIE _ _ _ E _);intros ps p sh D;exact(Ykam F _ _ _ _ _ D Q).
Qed.
Local Opaque Ykap.
Lemma Ykas L:List.Forall(@YNL F)L ->@Yds F(YaX(Ykaq L)).
Proof. induction 1 as[|[f n]r P _ IH];[exact Ykar|exact(YIE _ _ _ IH P)]. Qed.
Lemma run_decl:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yh guestFn_run_precompile,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcLL:FLOOKUP Yi(strlit "frame_prologue")=Some([],(Yh guestFn_frame_prologue,One)).
Proof. vm_compute;reflexivity. Qed.


End Start.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Ykah Yaa7.


End Round.
End QK9.

Module QNi.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV Qqt Qa5U QdM4 QhL QoW QhI QkL QXu.
Open Scope N_scope.

 
 
Definition Ykat:=Yua(YaPh FEMPTY) (strlit "trap_with") |+ (strlit "fq12_inv",Qa6D.Yazw).
Lemma Ykau {F}:@Yds F(YaX Ykat).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
refine(YmM _ _ _ _ _ _ _ D YkaN);apply YI6,YaPi.
intros f args p sh n L Q;apply(YaK2 _ _ _ _ _ L);unfold YaX in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
 
Definition Ykav m(T:list row) (a:nat*(mlstring*list rng)):=YkXb m(fst a)T(snd a).
Definition Ykaw:list(nat*(mlstring*list rng)):=[(400%nat,(strlit "trap_with",[top]));
(400%nat,(strlit "udivmod",[top;top]));
(400%nat,(strlit "charge_gas",[top]));
(400%nat,(strlit "alloc",[top]));
(400%nat,(strlit "bn254_init",[]));
(400%nat,(strlit "heap_mark",[]));
(400%nat,(strlit "bswap64",[top]));
(400%nat,(strlit "u256_lt",[top;top]));
(400%nat,(strlit "u256_is_zero",[top]));
(400%nat,(strlit "u256_sub",[top;top]));
(400%nat,(strlit "fq_mul",[top;top]));
(400%nat,(strlit "fq_to_mont",[top]));
(400%nat,(strlit "u256_add",[top;top]));
(400%nat,(strlit "fq_add",[top;top]));
(400%nat,(strlit "u256_eq",[top;top]));
(400%nat,(strlit "heap_release",[top]));
(400%nat,(strlit "fq_sub",[top;top]));
(400%nat,(strlit "fq2_mul",[top;top;top]));
(400%nat,(strlit "u256_limb",[top;top]));
(400%nat,(strlit "fq_neg",[top]));
(400%nat,(strlit "fq_inv",[top]));
(400%nat,(strlit "fq_from_mont",[top]));
(400%nat,(strlit "st_be32",[top;top]));
(400%nat,(strlit "st_be64",[top;top]));
(400%nat,(strlit "u256_to_be32",[top;top]));
(400%nat,(strlit "memcpy",[top;top;(32,32)]));
(400%nat,(strlit "memcpy",[top;top;(48,48)]));
(400%nat,(strlit "memcpy",[top;top;(64,64)]));
(400%nat,(strlit "memcpy",[top;top;(96,96)]));
(400%nat,(strlit "memcpy",[top;top;(128,128)]));
(400%nat,(strlit "memcpy",[top;top;(144,144)]));
(400%nat,(strlit "memcpy",[top;top;(192,192)]));
(400%nat,(strlit "memcpy",[top;top;(288,288)]));
(400%nat,(strlit "memcpy",[top;top;(384,384)]));
(1200%nat,(strlit "memcpy",[top;top;(576,576)]));
(1200%nat,(strlit "memcpy",[top;top;(1152,1152)]));
(400%nat,(strlit "memzero",[top;(16,16)]));
(400%nat,(strlit "memzero",[top;(32,32)]));
(400%nat,(strlit "memzero",[top;(64,64)]));
(400%nat,(strlit "memzero",[top;(96,96)]));
(400%nat,(strlit "memzero",[top;(128,128)]));
(400%nat,(strlit "memzero",[top;(192,192)]));
(400%nat,(strlit "memzero",[top;(288,288)]));
(400%nat,(strlit "memzero",[top;(384,384)]));
(1200%nat,(strlit "memzero",[top;(416,416)]));
(1200%nat,(strlit "memzero",[top;(576,576)]));
(1200%nat,(strlit "memzero",[top;(1152,1152)]));
(400%nat,(strlit "is_zero_bytes",[top;(16,16)]));
(400%nat,(strlit "is_zero_bytes",[top;(32,32)]));
(400%nat,(strlit "is_zero_bytes",[top;(47,47)]));
(400%nat,(strlit "is_zero_bytes",[top;(64,64)]));
(400%nat,(strlit "is_zero_bytes",[top;(96,96)]));
(400%nat,(strlit "is_zero_bytes",[top;(128,128)]));
(400%nat,(strlit "is_zero_bytes",[top;(384,384)]));
(400%nat,(strlit "memeq",[top;top;(32,32)]));
(400%nat,(strlit "memeq",[top;top;(64,64)]));
(400%nat,(strlit "memeq",[top;top;(96,96)]));
(400%nat,(strlit "memeq",[top;top;(384,384)]));
(1200%nat,(strlit "memeq",[top;top;(576,576)]));
(400%nat,(strlit "u256_from_be",[top;(32,32)]));
(400%nat,(strlit "bit_length64",[top]));
(400%nat,(strlit "u256_bit_length",[top]));
(400%nat,(strlit "u256_bit",[top;top]));
(400%nat,(strlit "memcpy",[top;top;(0,128)]));
(400%nat,(strlit "memzero",[top;(0,128)]));
(400%nat,(strlit "memcpy",[top;top;(0,96)]));
(400%nat,(strlit "memzero",[top;(0,96)]));
(400%nat,(strlit "memzero",[top;(12,12)]));
(400%nat,(strlit "buffer_read",[top;top;(0,0);(128,128);top]));
(400%nat,(strlit "buffer_read",[top;top;(0,0);(96,96);top]));
(400%nat,(strlit "max",[(0,256);(0,256)]));
(400%nat,(strlit "fq_mul_small",[top;top]));
(400%nat,(strlit "fq_mul_small",[top;(0,82)]));
(400%nat,(strlit "fq12_reduce",[top]));
(400%nat,(strlit "fq12_mul",[top;top;top]));
(400%nat,(strlit "fq12_sqr",[top;top]));
(400%nat,(strlit "fe_mul",[(1,1);top;top;top]));
(400%nat,(strlit "fe_sqr",[(1,1);top;top]));
(400%nat,(strlit "fe_add",[(1,1);top;top;top]));
(400%nat,(strlit "fe_sub",[(1,1);top;top;top]));
(400%nat,(strlit "fe_neg",[(1,1);top;top]));
(400%nat,(strlit "fe_mul_small",[(1,1);top;top;top]));
(400%nat,(strlit "fe_is_zero",[(1,1);top]));
(400%nat,(strlit "fe_eq",[(1,1);top;top]));
(400%nat,(strlit "fe_set_zero",[(1,1);top]));
(400%nat,(strlit "fe_set_one",[(1,1);top]));
(400%nat,(strlit "ecp_set_inf",[(1,1);top]));
(400%nat,(strlit "ecp_is_inf",[(1,1);top]));
(400%nat,(strlit "ecp_double",[(1,1);top;top]));
(400%nat,(strlit "ecp_add",[(1,1);top;top;top]));
(400%nat,(strlit "ecp_mul",[(1,1);top;top;top]));
(400%nat,(strlit "fe_mul",[(2,2);top;top;top]));
(400%nat,(strlit "fe_sqr",[(2,2);top;top]));
(400%nat,(strlit "fe_add",[(2,2);top;top;top]));
(400%nat,(strlit "fe_sub",[(2,2);top;top;top]));
(400%nat,(strlit "fe_neg",[(2,2);top;top]));
(400%nat,(strlit "fe_mul_small",[(2,2);top;top;top]));
(400%nat,(strlit "fe_is_zero",[(2,2);top]));
(400%nat,(strlit "fe_eq",[(2,2);top;top]));
(400%nat,(strlit "fe_set_zero",[(2,2);top]));
(400%nat,(strlit "fe_set_one",[(2,2);top]));
(400%nat,(strlit "ecp_set_inf",[(2,2);top]));
(400%nat,(strlit "ecp_is_inf",[(2,2);top]));
(400%nat,(strlit "ecp_double",[(2,2);top;top]));
(400%nat,(strlit "ecp_add",[(2,2);top;top;top]));
(400%nat,(strlit "ecp_mul",[(2,2);top;top;top]));
(400%nat,(strlit "fe_mul",[(12,12);top;top;top]));
(400%nat,(strlit "fe_sqr",[(12,12);top;top]));
(400%nat,(strlit "fe_add",[(12,12);top;top;top]));
(400%nat,(strlit "fe_sub",[(12,12);top;top;top]));
(400%nat,(strlit "fe_neg",[(12,12);top;top]));
(400%nat,(strlit "fe_mul_small",[(12,12);top;top;top]));
(400%nat,(strlit "fe_is_zero",[(12,12);top]));
(400%nat,(strlit "fe_eq",[(12,12);top;top]));
(400%nat,(strlit "fe_set_zero",[(12,12);top]));
(400%nat,(strlit "fe_set_one",[(12,12);top]));
(400%nat,(strlit "ecp_set_inf",[(12,12);top]));
(400%nat,(strlit "ecp_is_inf",[(12,12);top]));
(400%nat,(strlit "ecp_double",[(12,12);top;top]));
(400%nat,(strlit "ecp_add",[(12,12);top;top;top]));
(400%nat,(strlit "ecp_linefunc",[(12,12);top;top;top;top;top]));
(400%nat,(strlit "bn254_parse_g1",[top;top]));
(400%nat,(strlit "bn254_parse_g2",[top;top]));
(400%nat,(strlit "bn254_g1_to_bytes",[top;top]));
(400%nat,(strlit "bn254_g1_add",[top;top]));
(400%nat,(strlit "bn254_g1_mul",[top;top]));
(400%nat,(strlit "fq12_twist",[top;top]));
(400%nat,(strlit "fq12_cast",[top;top]));
(400%nat,(strlit "fq12_frob",[top;top]));
(400%nat,(strlit "bn254_miller_raw",[top;top;top;top]));
(3000%nat,(strlit "fq12_pow_words",[top;top;top;(44,44)]));
(1%nat,(strlit "bn254_pairing_check",[top;top]))].
Definition Ykax:list row:=Eval vm_compute in List.fold_left(Ykav Ykat)Ykaw([]:list row).
 
Definition Ykay(a b:rng):=andb(fst a=?fst b) (snd a=?snd b).
Fixpoint list_eqb {A} (e:A ->A ->bool) (l m:list A):bool:=match l,m with[],[]=>true|a::r,b::q=>if e a b then list_eqb e r q else false|_,_=>false end.
Definition Ykaz(a b:row):=if YgZ(fst a) (fst b)then if list_eqb Ykay(fst(snd a)) (fst(snd b))then if fst(snd(snd a))=?fst(snd(snd b))then Ykay(snd(snd(snd a))) (snd(snd(snd b)))else false else false else false.
Lemma Ykb0 a b:Ykay a b=true ->a=b.
Proof. destruct a,b;unfold Ykay;cbn[fst snd];intro H;apply andb_true_iff in H as[H0 H1];apply N.eqb_eq in H0,H1;congruence. Qed.
Lemma Ykb1 {A} (e:A ->A ->bool):(forall a b,e a b=true ->a=b) ->forall l m,list_eqb e l m=true ->l=m.
Proof.
intros E;induction l as[|a l IH];intros[|b m]H;cbn[list_eqb]in H;try discriminate H;[reflexivity|].
destruct(e a b)eqn:Q;[|discriminate H];rewrite(E a b Q),(IH m H);reflexivity.
Qed.
Lemma row_same a b:Ykaz a b=true ->a=b.
Proof.
destruct a as[f[args[n r]]],b as[f' [args' [n' r']]];unfold Ykaz;cbn[fst snd];intro H.
destruct(YeO f f');[|discriminate H];destruct(list_eqb Ykay args args')eqn:Q;[|discriminate H];destruct(N.eqb_spec n n');[|discriminate H].
apply Ykb0 in H;apply(Ykb1 _ Ykb0)in Q;congruence.
Qed.
Lemma Ykb2:list_eqb Ykaz(List.fold_left(Ykav Ykat)Ykaw[])Ykax=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ykb3:List.fold_left(Ykav Ykat)Ykaw[]=Ykax.
Proof. exact(Ykb1 _ row_same _ _ Ykb2). Qed.
Lemma Ykb4 {F} m T a:@Yds F(YaX m) ->List.Forall(row_fine F)T ->List.Forall(row_fine F) (Ykav m T a).
Proof. intros Env All;destruct a as[n a];unfold Ykav;cbn[fst snd];exact(YkXd F m n T a Env All). Qed.
Lemma fold_keeps {A B} (f:A ->B ->A) (P:A ->Prop):(forall T a,P T ->P(f T a)) ->forall l T,P T ->P(List.fold_left f l T).
Proof. intros Step;induction l as[|a l IH];intros T H;[exact H|exact(IH _(Step T a H))]. Qed.
Lemma Ykb5 {F} m l:@Yds F(YaX m) ->forall T,List.Forall(row_fine F)T ->List.Forall(row_fine F) (List.fold_left(Ykav m)l T).
Proof. intros Env;exact(fold_keeps(Ykav m) (List.Forall(row_fine F)) (fun T a=>@Ykb4 F m T a Env)l). Qed.
Theorem Ykb6 {F}:List.Forall(row_fine F)Ykax.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (Ykb5 Ykat Ykaw Ykau[] (List.Forall_nil _))_ Ykb3). Qed.
Section Bodies.
Variable F:Type.
 
Lemma Ykb7 T p n:List.Forall(row_fine F)T ->match record_body Ykat T 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Ycm F YI p n.
Proof.
intros All;destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ Ykau All) (YkXc F _ _ 400 Ykau All)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End Bodies.
End QNi.

Module QZ9.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition Ykb8(e:exp 64):option mlstring:=match e with Var Local x=>Some x|RField _(Var Local x)=>Some x|_=>None end.
Definition Ykb9(i:mlstring) (e:exp 64):option N:=match e with
|Var Local x=>if YgZ i x then Some 1 else None
|Panop Mul[Var Local x;panLang.Const w]=>if YgZ i x then Some(w2n w)else None|_=>None end.
 
Definition YkbA i(e:exp 64):option(mlstring*exp 64*N):=match e with
|Op asm.Add[b;t]=>match Ykb8 b,Ykb9 i t with Some x,Some w=>Some(x,b,w)|_,_=>None end|_=>None end.
Fixpoint loads i(e:exp 64):option(mlstring*exp 64*N):=match e with
|panLang.Load One a|LoadByte a=>match YkbA i a with Some r=>Some r|None=>loads i a end
|RField _ a|panLang.Load _ a=>loads i a
|Op _[a]=>loads i a
|Op _[a;b]|Panop _[a;b]|Cmp _ a b|panLang.Shift _ a b=>match loads i a with Some r=>Some r|None=>loads i b end
|_=>None end.
Fixpoint YkbB i(l:list(exp 64)):option(mlstring*exp 64*N):=match l with[]=>None|e::r=>match loads i e with Some x=>Some x|None=>YkbB i r end end.
Definition clear i x(r:option(mlstring*exp 64*N)):option(mlstring*exp 64*N):=if YgZ x i then None else match r with Some(y,b,w)=>if YgZ x y then None else r|None=>None end.
Fixpoint must i(p:prog 64):option(mlstring*exp 64*N):=match p with
|Dec x _ e q=>match loads i e with Some r=>Some r|None=>clear i x(must i q)end
|Assign _ _ e=>loads i e
|panLang.Store d e|StoreByte d e=>YkbB i[d;e]
|Seq a b=>match must i a with Some r=>Some r|None=>if framed i a then match must i b with Some(y,c,w)=>if framed y a then Some(y,c,w)else None|None=>None end else None end
|If e _ _=>loads i e
|panLang.Call _ _ args|DecCall _ _ _ args _=>YkbB i args
|_=>None end.
Section Reads.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition YkbC s(b:exp 64) (j:word 64) (w:N):Prop:=exists c,eval s b=Some(ValWord c) /\YkX9(c+j*n2w w)%w.
Lemma YkbD a b:YgZ a b=true ->a=b.
Proof. destruct(YeO a b);[auto|discriminate]. Qed.
Lemma YkbE w:ordinaryDomain w ->YkX9 w.
Proof. intro D;destruct(YB5 _ D)as[L H];change(2701131776<=w2n w)in L;change(w2n w+8<=33806089704)in H;split;lia. Qed.
Lemma YkbF s i j e x b w a:YkbA i e=Some(x,b,w) ->Ya s i j ->eval s e=Some(ValWord a) ->YkX9 a ->Ykb8 b=Some x/\YkbC s b j w.
Proof.
intros Q I E N;unfold YkbA in Q.
destruct e as[ | | | | | | | | |f es| | | | | |];try discriminate Q;destruct f;try discriminate Q.
destruct es as[|b0[|t[|? ?]]];try discriminate Q.
destruct(Ykb8 b0)as[x0|]eqn:Bn;[|discriminate Q];destruct(Ykb9 i t)as[w0|]eqn:St;[|discriminate Q];injection Q as<- <- <-;split;[exact Bn|].
cbn[eval extra.OPT_MMAP]in E;destruct(eval s b0)as[vb|]eqn:Eb;[|discriminate E].
assert(T:eval s t=Some(ValWord(j*n2w w0)%w)).
{ unfold Ya in I;destruct t as[ |k y| | | | | | | | |g gs| | | | |];try discriminate St.
- destruct k;[|discriminate St];cbn[Ykb9]in St;destruct(YgZ i y)eqn:Nm;[|discriminate St];injection St as<-;apply YkbD in Nm;subst y.
cbn[eval];rewrite I;do 3 f_equal;rewrite<-(n2w_w2n j)at 2;rewrite word_mul_n2w,N.mul_1_r;symmetry;apply n2w_w2n.
- cbn[Ykb9]in St;destruct g;destruct gs as[|q0[|q1[|? ?]]];try discriminate St;
(destruct q0 as[ |[]y| | | | | | | | | | | | | |];try discriminate St);try(destruct q1 as[m| | | | | | | | | | | | | | |];discriminate St).
destruct q1 as[m| | | | | | | | | | | | | | |];try discriminate St.
destruct(YgZ i y)eqn:Nm;[|discriminate St];injection St as<-;apply YkbD in Nm;subst y;cbn[eval extra.OPT_MMAP];rewrite I;cbn;rewrite n2w_w2n;reflexivity. }
rewrite T in E;destruct vb as[[c]|?|? ?];cbn in E;try discriminate E;exists c;split;[exact Eb|].
injection E as E;rewrite(proj1 WORD_ADD_0)in E;rewrite E;exact N.
Qed.
Lemma YkbG i j:forall e s x b w v,mapped s ->Ya s i j ->loads i e=Some(x,b,w) ->eval s e=Some v ->Ykb8 b=Some x/\YkbC s b j w.
Proof.
fix IH 1;intros e s x b w v M I Q E;pose proof(proj2 M)as D.
destruct e as[c|k y|es|n e|nm fs|nm e|sh e|e|e|f es|f es|c a1 a2|h a1 a2| | |];cbn[loads]in Q;try discriminate Q.
- cbn[eval]in E;destruct(eval s e)as[v0|]eqn:V;[|discriminate E];exact(IH e s x b w v0 M I Q V).
- cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[a]|?|? ?]|]eqn:V;try discriminate E.
destruct sh;try exact(IH e s x b w _ M I Q V);destruct(YkbA i e)as[r|]eqn:A;[injection Q as ->|exact(IH e s x b w _ M I Q V)].
refine(YkbF s i j e x b w a A I V _);rewrite D in E;unfold mem_load in E;cbn[mem_load_f]in E;apply YkbE.
destruct(classical_dec _)as[Y|]in E;[exact Y|discriminate E].
- cbn[eval]in E;destruct(eval s e)as[[[a]|?|? ?]|]eqn:V;try discriminate E.
destruct(YkbA i e)as[r|]eqn:A;[injection Q as ->|exact(IH e s x b w _ M I Q V)].
refine(YkbF s i j e x b w a A I V _);destruct(mem_load_byte _ _ _ _)as[z|]eqn:L in E;[|discriminate E];exact(YkXA _(byte_read _ _ _ _ _ D L)).
- destruct es as[|a1[|a2[|? ?]]];try discriminate Q;cbn[eval extra.OPT_MMAP]in E;destruct(eval s a1)as[v1|]eqn:V1;try discriminate E.
+exact(IH a1 s x b w v1 M I Q V1).
+destruct(eval s a2)as[v2|]eqn:V2;[|discriminate E];destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- destruct es as[|a1[|a2[|? ?]]];try discriminate Q;cbn[eval extra.OPT_MMAP]in E;destruct(eval s a1)as[v1|]eqn:V1;try discriminate E.
destruct(eval s a2)as[v2|]eqn:V2;[|discriminate E];destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- cbn[eval]in E;destruct(eval s a1)as[v1|]eqn:V1;[|discriminate E];destruct(eval s a2)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- cbn[eval]in E;destruct(eval s a1)as[v1|]eqn:V1;[|discriminate E];destruct(eval s a2)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
Qed.
Lemma YkbH i j s x b w l:forall vs,mapped s ->Ya s i j ->YkbB i l=Some(x,b,w) ->extra.OPT_MMAP(eval s)l=Some vs ->Ykb8 b=Some x/\YkbC s b j w.
Proof.
induction l as[|e r IH];intros vs M I Q E;[discriminate Q|];cbn[YkbB extra.OPT_MMAP]in Q,E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[ws|];[|discriminate E].
destruct(loads i e)as[q|]eqn:L;[injection Q as ->;exact(YkbG i j e s x b w v M I L V)|exact(IH ws M I Q eq_refl)].
Qed.
Lemma YkbI s t b x:Ykb8 b=Some x ->FLOOKUP(locals s)x=FLOOKUP(locals t)x ->eval s b=eval t b.
Proof.
intros Q E;destruct b as[ |k y| |n e| | | | | | | | | | | |];try discriminate Q;[destruct k;[|discriminate Q];injection Q as ->;exact E|].
destruct e as[ |k y| | | | | | | | | | | | | |];try discriminate Q;destruct k;[|discriminate Q];injection Q as ->;cbn[eval];rewrite E;reflexivity.
Qed.
Lemma YkbJ s t b x j w:Ykb8 b=Some x ->FLOOKUP(locals s)x=FLOOKUP(locals t)x ->YkbC s b j w ->YkbC t b j w.
Proof. intros Q E(c&V&N);exists c;split;[rewrite<-(YkbI s t b x Q E);exact V|exact N]. Qed.
Lemma YkbK i j:forall p s u x b w,mapped s ->Ya s i j ->must i p=Some(x,b,w) ->evaluate(p,s)=(None,u) ->Ykb8 b=Some x/\YkbC s b j w.
Proof.
induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |kind f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s u x b w M I Q E;cbn[must]in Q;try discriminate Q;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(loads i e)as[r|]eqn:L;[injection Q as ->;exact(YkbG i j e s x b w v M I L V)|].
destruct(bool_decide _)in E;[|discriminate E];destruct(evaluate(p,_))as[r1 u1]eqn:P;injection E as ->_.
unfold clear in Q;destruct(YeO y i)as[->|Di];[discriminate Q|];destruct(must i p)as[[[y0 c]w']|]eqn:Mp;[|discriminate Q].
destruct(YeO y y0)as[->|Dy];[discriminate Q|];injection Q as -> -> ->.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in P.
assert(Oth:forall z,y<>z ->FLOOKUP(locals(set_var y v s))z=FLOOKUP(locals s)z).
{ intros z Dz;change(FLOOKUP(locals s|+ (y,v))z=FLOOKUP(locals s)z);rewrite FLOOKUP_UPDATE;destruct(decide(y=z));congruence. }
assert(I1:Ya(set_var y v s)i j)by(unfold Ya;rewrite(Oth i Di);exact I).
destruct(IHp(set_var y v s)u1 x b w(M:mapped(set_var y v s))I1 eq_refl P)as[Bn N];split;[exact Bn|].
exact(YkbJ _ s b x j w Bn(Oth x Dy)N).
- destruct(eval s e)as[w0|]eqn:V;[|discriminate E];exact(YkbG i j e s x b w w0 M I Q V).
- destruct(eval s d)as[v1|]eqn:V1;[|discriminate E];destruct(eval s e)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
refine(YkbH i j s x b w[d;e] [v1;v2]M I Q _);cbn[extra.OPT_MMAP];rewrite V1,V2;reflexivity.
- destruct(eval s d)as[v1|]eqn:V1;[|discriminate E];destruct(eval s e)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
refine(YkbH i j s x b w[d;e] [v1;v2]M I Q _);cbn[extra.OPT_MMAP];rewrite V1,V2;reflexivity.
- destruct(evaluate(p1,s))as[[z|]u1]eqn:P1;[discriminate E|].
destruct(must i p1)as[r|]eqn:M1;[injection Q as ->;exact(IHp1 s u1 x b w M I eq_refl P1)|].
destruct(framed i p1)eqn:Fi;[|discriminate Q];destruct(must i p2)as[[[y c]w']|]eqn:M2;[|discriminate Q];destruct(framed y p1)eqn:Fy;[|discriminate Q];injection Q as -> -> ->.
assert(Si:FLOOKUP(locals u1)i=FLOOKUP(locals s)i)by exact(Ybk _ _ Fi s u1 None P1 ltac:(cbn;auto)).
assert(Sx:FLOOKUP(locals u1)x=FLOOKUP(locals s)x)by exact(Ybk _ _ Fy s u1 None P1 ltac:(cbn;auto)).
destruct(IHp2 u1 u x b w(YQ _ _ _ _ P1 M)ltac:(unfold Ya;rewrite Si;exact I)eq_refl E)as[Bn N];split;[exact Bn|exact(YkbJ u1 s b x j w Bn Sx N)].
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];exact(YkbG i j e s x b w v M I Q V).
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:V;[|discriminate E];exact(YkbH i j s x b w args vs M I Q V).
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:V;[|discriminate E];exact(YkbH i j s x b w args vs M I Q V).
Qed.
Variable c:cmp.
Variable e:exp 64.
Variable i x:mlstring.
Variable b:exp 64.
Variable w:N.
Variable body:prog 64.
Let g:exp 64:=Cmp c(Var Local i)e.
Hypothesis Must:must i body=Some(x,b,w).
Hypothesis Fixed:framed x body=true.
Hypothesis Step:framed_stride i body=Some 1.
Hypothesis Pos:0<w.
Hypothesis Small:w<=2^62.
Variable price:N.
Hypothesis Pay:@Ycm F YI body price.
Theorem read_loop:YHl w<dimword 64 ->@Ycm F YI(While g body) (YI(While g body)+(YI(While g body)+price)*(YHl w+1)).
Proof.
intros Cap s r t n M E Nt W.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W;rewrite Q in W;injection W as<-;lia. }
set(near:=fun j:N=>Ykb8 b=Some x/\YkbC s b(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YHl w).
{ intros m All;destruct(All 0 ltac:(lia))as(_&a&A&_).
refine(record_room(a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(_&a' &A' &N);rewrite A in A';injection A' as<-.
replace(a+j0*n2w w+n2w(j*w))%w with(a+(j0+n2w j)*n2w w)%w;[exact N|exact(YkXS a j0 j w)]. }
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YHl w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)x=FLOOKUP(locals s)x/\m=YHl w+1-v).
refine(Ynt YI g body inv price _(YHl w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[reflexivity|lia]]]]]. }
intros st m z res u(v&Idx&Le&Done&Map&Dt& ->)Test NZ Fuel Run OK.
split;[intros k0 K0;exact(Pay(dec_clock st)_ _ _ Map Run OK K0)|].
pose proof(Yary _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkbK i _ body(dec_clock st)u x b w Map Idx Must Run)as[Bn N];split;[exact Bn|exact(YkbJ(dec_clock st)s b x _ w Bn Dt N)]. }
assert(Lt:v<YHl w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YHl w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkXT;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YQ _ _ _ _ Run Map)|split;[|reflexivity]].
rewrite<-Dt;exact(Ybk _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
Qed.
End Reads.
Definition YkbL(price:prog 64 ->option N) (e:exp 64)p:option N:=match e with
|Cmp _(Var Local i)_=>match must i p with None=>None|Some(x,_,w)=>
if andb(framed x p) (andb(0<?w) (andb(w<=?2^62) (YHl w<?dimword 64)))then match framed_stride i p,price p with
|Some 1,Some n=>Some(YI(While e p)+(YI(While e p)+n)*(YHl w+1))|_,_=>None end else None end
|_=>None end.
Theorem YkbM {F} price e p n:(forall q k,price q=Some k ->@Ycm F YI q k) ->YkbL price e p=Some n ->@Ycm F YI(While e p)n.
Proof.
intros Pay Q;unfold YkbL in Q;destruct e as[ | | | | | | | | | | |c a z| | | |];try discriminate Q;destruct a as[ |k i| | | | | | | | | | | | | |];try discriminate Q;destruct k;[|discriminate Q].
destruct(must i p)as[[[x b]w]|]eqn:Mu;[|discriminate Q];destruct(andb _ _)eqn:Ok in Q;[|discriminate Q].
apply andb_true_iff in Ok as[Fx Ok];apply andb_true_iff in Ok as[P0 Ok];apply andb_true_iff in Ok as[P1 P2];apply N.ltb_lt in P0,P2;apply N.leb_le in P1.
destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[k|]eqn:Pk;[|discriminate Q];injection Q as<-.
exact(read_loop c z i x b w p Mu Fx St P0 P1 k(Pay p k Pk)P2).
Qed.
End QZ9.

Module Qyf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition lower(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Definition YkbN(L:list text)m T n e q:option N:=let body b:=option_map rc(price(known m T) (any_loop L m)n b[])in
lower(YkbL body e q) (lower(YkXZ body e q) (any_loop L m e q)).
Definition read_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (YkbN L(fst a) (snd a)n)n p l.


Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma YkbO a b p n:(forall k,a=Some k ->@Ycm F YI p k) ->(forall k,b=Some k ->@Ycm F YI p k) ->lower a b=Some n ->@Ycm F YI p n.
Proof.
intros A B Q;destruct a as[x|],b as[y|];cbn[lower]in Q;try discriminate Q;injection Q as<-;[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_dec x y)as[-> | ->];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma YkbP n m T:@Yds F(YaX m) ->List.Forall(row_fine F)T ->loops_ok(YkbN L m T n)F.
Proof.
intros Env All e q k Q;unfold YkbN in Q;cbv zeta in Q.
assert(Pay:forall b c,option_map rc(price(known m T) (any_loop L m)n b[])=Some c ->@Ycm F YI b c).
{ intros b c P s r t j M E Nt W;destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (any_loop_ok F L Ls m Env)b s[]o M(knows_none F s)B r t j E Nt W)). }
refine(YkbO _ _ _ k _ _ Q);[intros c R;exact(YkbM _ e q c Pay R)|intros c Q'].
refine(YkbO _ _ _ c _ _ Q');intros c' R;[exact(YkXa _ e q c' Pay R)|exact(any_loop_ok F L Ls m Env e q c' R)].
Qed.




End Sound.
End Qyf.

Module QmM.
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


Import QdLh QxA QdLB QaP QcV QbS Qqt QJ QAQ Qvl QkL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work YI.

 
Arguments meets {F}.
Arguments join_l {F}.
Arguments join_r {F}.
Arguments while_not_break {F}.
Arguments knows_kept {F}.
Arguments meets_scope {F}.
Arguments ranges_args {F}.
Ltac reveal:=cbn[rc].
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac done_with t:=split;[reveal;lia|t].
Lemma YkbQ(x y:word 64):w2n(word_or x y)=N.lor(w2n x) (w2n y).
Proof.
unfold word_or;rewrite w2n_n2w;apply N.mod_small.
destruct(N.eq_dec(N.lor(w2n x) (w2n y))0)as[->|D];[reflexivity|].
change(dimword 64)with(2^64);apply N.log2_lt_pow2;[lia|];rewrite N.log2_lor.
assert(B:forall z:word 64,N.log2(w2n z)<64).
{ intro z;pose proof(w2n_lt z)as L;change(dimword 64)with(2^64)in L;destruct(N.eq_dec(w2n z)0)as[->|];[reflexivity|apply N.log2_lt_pow2;lia]. }
pose proof(B x);pose proof(B y);lia.
Qed.
 
Definition YkbR(l:renv) (e:exp 64):rng:=match e with
|Op asm.Or[a;b;c;d]=>let z x:=N.size(snd(flat(range l x)))in(0,2^N.max(N.max(z a) (z b)) (N.max(z c) (z d))-1)
|_=>range l e end.
Lemma YkbS x y k:x<=y ->N.size y<=k ->x<2^k.
Proof. intros A K;eapply N.le_lt_trans;[exact A|eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]]. Qed.
Lemma YkbT {F} (s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(YkbR l e)v.
Proof.
intros K e v E;destruct e as[ | | | | | | | | |f es| | | | | |];try exact(range_sound s l K _ v E);destruct f;try exact(range_sound s l K _ v E).
destruct es as[|a[|b[|c[|d[|? ?]]]]];try exact(range_sound s l K _ v E);cbn[YkbR].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E];destruct(eval s c)as[vc|]eqn:Ec;[|discriminate E];destruct(eval s d)as[vd|]eqn:Ed;[|discriminate E].
pose proof(range_sound s l K a va Ea)as Ra;pose proof(range_sound s l K b vb Eb)as Rb;pose proof(range_sound s l K c vc Ec)as Rc;pose proof(range_sound s l K d vd Ed)as Rd.
destruct va as[[a0]|?|? ?],vb as[[b0]|?|? ?],vc as[[c0]|?|? ?],vd as[[d0]|?|? ?];try discriminate E.
apply flat_inside in Ra,Rb,Rc,Rd;cbn in E;injection E as<-.
set(x:=snd(flat(range l a)))in*;set(y:=snd(flat(range l b)))in*;set(z:=snd(flat(range l c)))in*;set(t:=snd(flat(range l d)))in*;clearbody x y z t.
set(k:=N.max(N.max(N.size x) (N.size y)) (N.max(N.size z) (N.size t))).
assert(L:w2n(word_or a0(word_or b0(word_or c0(word_or d0(n2w 0)))))<2^k).
{ rewrite !YkbQ;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r.
repeat apply lor_below;[apply(YkbS _ x)|apply(YkbS _ y)|apply(YkbS _ z)|apply(YkbS _ t)];first[tauto|unfold k;lia]. }
apply inside_of;cbn[fst snd];split;[apply N.le_0_l|apply N.lt_le_pred in L;rewrite N.sub_1_r;exact L].
Qed.
Section Cost.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint cost(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YI p in match p with
|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(cost q(setr x(YkbR l e)l))
|Seq a b=>match cost a l with None=>None|Some r=>match rn r with
|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match cost b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end
|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(cost b(refine e false l))else if 1<=?fst g then charged c(cost a(refine e true l))else
match cost a(refine e true l),cost b(refine e false l)with
|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end
|While e q=>match turns c e(cost q)fuel l with Some r=>Some r|None=>
match X l e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end
|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with
|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|Some(d,Some(_,(key,h)))=>match cost h(setr key top l)with None=>None
|Some r=>Some {|rc:=c+n+rc r;rn:=join(Some(match d with Some(Local,x)=>setr x ret l|_=>l end)) (rn r);rb:=rb r;rr:=rr r|} end end end
|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (cost q(setr x ret l))end
|_=>None end.
End Cost.
Section Reached.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YDb f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->
forall(s:state 64 F)vs,reached root start body s ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->
forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->
k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Hypothesis Ts:forall f args out,T f args=Some out ->YDb f args out.
Definition YJ2:=forall l e q n,X l e q=Some n ->forall(s:state 64 F)r t k,reached root start(While e q)s ->knows s l ->mapped s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e q)s=Some k ->k<=n.
Hypothesis Xs:YJ2.
Lemma Y1H f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->knows s l ->args=es ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R Rb M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs Rb M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition YkbU p(g:renv ->option result2):=forall(s:state 64 F)l o,reached root start p s ->mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI p s=Some k ->meets o r t k.
Lemma YkbV e q step next:YkbU q step ->YkbU(While e q)next ->YkbU(While e q) (turn_once(YI(While e q))e step next).
Proof.
intros Step Next s l o Re M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YI(While e q))in*.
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
assert(Nz:w<>n2w 0)by(intro Q0;rewrite(proj2(bool_decide_spec _)Q0)in Z;discriminate Z);apply N.eqb_neq in C.
pose proof(reached_child _ _ _ _ _ _ Re(while_body_run e q s w V Nz C))as Rq.
pose proof(Step(dec_clock s)_ b Rq M Kr Sb ob u j B No J)as[Lb Out];pose proof(YQ _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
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
pose proof(Next u l' p(reached_child _ _ _ _ _ _ Re(while_next_run e q s w None u V Nz C B(or_introl eq_refl)))Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma YkbW e q step n:YkbU q step ->YkbU(While e q) (turns(YI(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o Re M K Q;rewrite turns_once in Q;[refine(YkbV e q step(fun _=>None)Step _ s l o Re M K Q);intros ? ? ? ? ? ? H;discriminate H|exact(YkbV e q step _ Step IH s l o Re M K Q)].
Qed.
Lemma YkbX kind f args:match kind with Some(_,Some _)=>False|_=>True end ->YkbU(panLang.Call kind f args) (cost T X fuel(panLang.Call kind f args)).
Proof.
intros NoH s l o Re M K Q r t k E Nt W;cbn[cost]in Q;cbv zeta in Q.
rewrite Ybb in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
unfold Yih in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YI(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection Q as<-;reveal;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls sh)by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(Y1H f args n ret args vs body ls sh s l ob u j Rw(reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls sh Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection Q as<-;
try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);
(eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
Qed.
Theorem YkbY:forall p,YkbU p(cost T X fuel p).
Proof.
fix IH 1;intros p s l o Re M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];
pose proof(conj E(conj W Q))as Keep;cbn[cost]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(YkbW e p(cost T X fuel p)fuel(IH p)s l o Re M K Tq r t k E Nt W)|].
destruct(X l e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs l e p n Xq s r t k Re K M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QO8.YaIS _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybk x(While e p)Fr s t None E Logic.I). }
all:rewrite Ybb in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(cost T X fuel p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
assert(Rq:reached root start p(set_var x v s))by(refine(reached_child _ _ _ _ _ _ Re(dec_run x sh e p s v V _));apply bool_decide_spec in Sh;congruence).
rewrite<-Ybb in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaN YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 Rq M(knows_set s l x _ v K(YkbT s l K e v V))P ob u j B Nt J).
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
- destruct(cost T X fuel p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaN YI p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M K Pa ob u j A No J)as[La Out].
assert(Lo:YI(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(cost T X fuel q _);[|discriminate Q]|];injection Q as<-;reveal;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?Ybb,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km);
(destruct(rn a);[destruct(cost T X fuel q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr];
[first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?Ybb,J in W;destruct(YaN YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(cost T X fuel q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u A)) (YQ _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YI(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(cost T X fuel q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(cost T X fuel p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(cost T X fuel p _);[|discriminate Q];destruct(cost T X fuel q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w V))as Rq;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr,Rq;rewrite<-Ybb in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaN YI q s)as[j J];rewrite J in W;pay W;pose proof(fun b=>IH q s(refine e false l)b Rq)as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(cost T X fuel q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(cost T X fuel p _)as[a|];[|discriminate Q];destruct(cost T X fuel q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaN YI p s)as[j J];rewrite J in W;pay W;pose proof(fun b=>IH p s(refine e true l)b Rq)as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(cost T X fuel p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|exact Out]. }
destruct(cost T X fuel p _)as[a|]eqn:Pa;[|discriminate Q];destruct(cost T X fuel q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct kind as[[dst[[tag[key h]]|]]|];[|destruct Keep as(E0&W0&Q0);exact(YkbX(Some(dst,None))f args I s l o Re M K Q0 r t k E0 Nt W0)|destruct Keep as(E0&W0&Q0);exact(YkbX None f args I s l o Re M K Q0 r t k E0 Nt W0)].
{ unfold Yih in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(cost T X fuel h _)as[p0|]eqn:P;[|destruct dst as[[[] ?]|];discriminate Q].
assert(Lo:rc o=YI(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+n+rc p0)by(destruct dst as[[[] ?]|];injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls sh)by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(Y1H f args n ret args vs body ls sh s l ob u j Rw(reached_child _ _ _ _ _ _ Re(called_run(Some(dst,Some(tag,(key,h))))f args s body ls sh Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
- specialize(Out _ eq_refl);destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
destruct dst as[[[]x]|];injection Q as<-;
try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);
first[exact(join_l _(Some l) (rn p0)l eq_refl K)|exact(join_l _(Some(setr x ret l)) (rn p0)_ eq_refl(knows_set(set_locals(locals s)u)l x ret _ K Out))].
- match type of B with _=(Some(Exception ?a0 ?b0),_)=>rename a0 into tg;rename b0 into v end.
destruct(bool_decide(tg=tag))eqn:Tg;[destruct(FLOOKUP(eshapes s)tg)as[sx|]eqn:Sx;[destruct(bool_decide(shape_of v=sx) &&is_valid_value s Local key v)eqn:Vd|]|];
try solve[injection E as<- <-;pay W;split;[lia|exact I]].
apply bool_decide_spec in Tg;subst tg;apply andb_true_iff in Vd as[Se Vd];apply bool_decide_spec in Se.
pose proof(reached_child _ _ _ _ _ _ Re(handler_run dst tag key h f args s body ls sh v u sx Ent B Sx Se Vd))as Rq.
destruct(YaN YI h(set_var key v(set_locals(locals s)u)))as[z Hz];rewrite Hz in W;pay W.
pose proof(IH h(set_var key v(set_locals(locals s)u))_ p0 Rq(YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l key top v K(top_all v))P r t z E Nt Hz)as[Lz Oz].
split;[lia|];destruct dst as[[[]x]|];injection Q as<-;cbn[rn rb rr];
(destruct r as[[]|];try exact Oz);destruct Oz as(mm&Em&Km);first[exact(join_r t(Some(setr x ret l)) (rn p0)mm Em Km)|exact(join_r t(Some l) (rn p0)mm Em Km)]. }
- unfold Yih in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(cost T X fuel p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls ret')by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(Y1H f args n ret args vs body ls ret' s l ob u j Rw(reached_child _ _ _ _ _ _ Re(bound_run x sh f args p s body ls ret' Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh))eqn:S1;cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'))eqn:S2;[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaN YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
apply bool_decide_spec in S1,S2;exact(IH p(set_var x v(set_locals(locals s)u))_ p0(reached_child _ _ _ _ _ _ Re(continuation_run x sh f args p s body ls ret' v u Ent B S1 S2)) (YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Price.

 
Lemma YkbZ m w T:@Yds F(YaX m) ->YiY root start(YaX w) ->List.Forall(row_fine F)T ->
forall f args out,known w T f args=Some out ->YDb f args out.
Proof.
intros Low Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;intros ps body sh D s vs _;refine(known_ok F m T Low All f args out _ ps body sh D s vs);unfold known;rewrite Q;reflexivity.
- destruct(YaX w f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh D s vs Re M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n D P s r t k Re M E Nt W)|intros v _;apply top_all].
Qed.
End Reached.
 
Definition Ykba(X:renv ->exp 64 ->prog 64 ->option N) (F:Type):=forall l e q n,X l e q=Some n ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e q,s)=(r,t) ->
r<>Some TimeOut ->source_work YI(While e q)s=Some k ->k<=n.
Lemma Ykbb {F} root(start:state 64 F)X:Ykba X F ->YJ2 root start X.
Proof. intros H l e q n Q s r t k _;exact(H l e q n Q s r t k). Qed.
 
Theorem cost_sound {F} T X n p(s:state 64 F)l o:rows_ok T F ->Ykba X F ->mapped s ->knows s l ->cost T X n p l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI p s=Some k ->meets o r t k.
Proof.
intros Ts Xs M K Q;refine(YkbY p s T X n _(Ykbb p s X Xs)p s l o(reached_root p s)M K Q).
intros f args out H ps body sh D s0 vs _;exact(Ts f args out H ps body sh D s0 vs).
Qed.
Fixpoint covers lo(l:list rng):bool:=match l with[]=>false|a::r=>andb(andb(fst a=?lo) (fst a<=?snd a)) (orb(snd a=?18446744073709551615) (covers(snd a+1)r))end.
Lemma Ykbc l:forall lo n,covers lo l=true ->lo<=n ->n<=18446744073709551615 ->exists a,List.In a l/\inside a n.
Proof.
induction l as[|a r IH];intros lo n Q L H;[discriminate Q|];cbn[covers]in Q;apply andb_true_iff in Q as[Q R];apply andb_true_iff in Q as[Q0 Q1];apply N.eqb_eq in Q0;pose proof(proj1(N.leb_le _ _)Q1)as Q2.
destruct(N.le_gt_cases n(snd a))as[Le|Gt].
- exists a;split;[left;reflexivity|];unfold inside;rewrite Q1;lia.
- apply orb_true_iff in R as[R|R];[apply N.eqb_eq in R;lia|].
destruct(IH _ n R ltac:(lia)H)as(b&Ib&Hb);exists b;split;[right;exact Ib|exact Hb].
Qed.
Fixpoint split_price T X n x p(l:list rng):option N:=match l with[]=>Some 0|a::r=>match cost T X n p[(x,a)]with None=>None
|Some o=>match split_price T X n x p r with Some d=>Some(N.max(rc o)d)|None=>None end end end.
 
Definition Ykbd(X:renv ->exp 64 ->prog 64 ->option N)T n(w:Yox)f:Yox:=match FLOOKUP Yi f with None=>w
|Some(ps,(p,_))=>match cost(known w T)X n p[]with Some o=>w|+ (f,rc o)|None=>YOW w f end end.
Lemma Ykbe {A B} (step:A ->B ->A) (P:A ->Prop):(forall a b,P a ->P(step a b)) ->forall l a,P a ->P(List.fold_left step l a).
Proof. intros H;induction l as[|b r IH];intros a Q;[exact Q|exact(IH _(H a b Q))]. Qed.
Section Sinks.
Context {F:Type} (root:prog 64) (start:state 64 F) (m:Yox) (X:renv ->exp 64 ->prog 64 ->option N).
Hypothesis Env:@Yds F(YaX m).
Hypothesis Xs:Ykba X F.
Lemma Yajj T w n p o:List.Forall(row_fine F)T ->YiY root start(YaX w) ->cost(known w T)X n p[]=Some o ->Yb2 root start p(rc o).
Proof.
intros All Wn B s r t k Re M E Nt W.
exact(proj1(YkbY root start _ _ n(YkbZ root start m w T Env Wn All) (Ykbb root start X Xs)p s[]o Re M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma Ykbf T n w f:List.Forall(row_fine F)T ->YiY root start(YaX w) ->
YiY root start(YaX(Ykbd X T n w f)).
Proof.
intros All Wn;unfold Ykbd;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Wn].
destruct(cost _ _ _ _ _)as[o|]eqn:B;[|exact(YarU root start w f Wn)].
exact(Y70 root start w f ps p sh(rc o)Wn D(Yajj T w n p o All Wn B)).
Qed.
Lemma Ykbg T n fs w:List.Forall(row_fine F)T ->YiY root start(YaX w) ->
YiY root start(YaX(List.fold_left(Ykbd X T n)fs w)).
Proof. intros All;exact(Ykbe(Ykbd X T n) (fun w=>YiY root start(YaX w)) (fun w f H=>Ykbf T n w f All H)fs w). Qed.
 
Lemma split_body T w n x p l c:List.Forall(row_fine F)T ->YiY root start(YaX w) ->covers 0 l=true ->
split_price(known w T)X n x p l=Some c ->Yb2 root start p c.
Proof.
intros All Wn Cv Q s r t k Re M E Nt W.
assert(Kn:exists a,List.In a l/\knows s[(x,a)]).
{ destruct(FLOOKUP(locals s)x)as[v|]eqn:V.
- assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w0]|?|? ?];[|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]].
destruct(Ykbc l 0(w2n w0)Cv ltac:(lia)ltac:(pose proof(w2n_lt w0)as Lt;change(dimword 64)with 18446744073709551616 in Lt;lia))as(a&Ia&Ha);exists a;split;[exact Ia|exact Ha]. }
destruct In0 as(a&Ia&Ra);exists a;split;[exact Ia|];intros y b u A L;cbn[rassoc]in A;destruct(YeO y x)as[->|];[|discriminate A].
injection A as<-;rewrite V in L;injection L as<-;exact Ra.
- exists(List.hd top l);split;[destruct l;[discriminate Cv|left;reflexivity]|].
intros y b u A L;cbn[rassoc]in A;destruct(YeO y x)as[->|];[rewrite V in L;discriminate L|discriminate A]. }
destruct Kn as(a&Ia&Kn).
assert(Pr:exists o,cost(known w T)X n p[(x,a)]=Some o/\rc o<=c).
{ clear -Q Ia;revert c Q Ia;induction l as[|b l IH];intros c Q Ia;[destruct Ia|];cbn[split_price]in Q.
destruct(cost(known w T)X n p[(x,b)])as[o|]eqn:P;[|discriminate Q];destruct(split_price _ _ _ _ _ l)as[d|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists o;split;[exact P|apply N.le_max_l]|].
destruct(IH d eq_refl Ia)as(o' &P' &L);exists o';split;[exact P'|exact(N.le_trans _ _ _ L(N.le_max_r _ _))]. }
destruct Pr as(o&P&L).
exact(N.le_trans _ _ _(proj1(YkbY root start _ _ n(YkbZ root start m w T Env Wn All) (Ykbb root start X Xs)p s _ o Re M Kn P r t k E Nt W))L).
Qed.
End Sinks.
End QmM.

Module QxR.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with
|Cmp asm.Lower(Var Local i) (Var Local n)=>if framed n p then match framed_stride i p,price p with
|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YI(While e p)+(YI(While e p)+b)*hi)|_,_=>None end else None
|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Ycm F YI p b ->mapped s ->
(forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Lower(Var Local i) (Var Local n)in
forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=YI(While e p)+(YI(While e p)+b)*hi.
Proof.
intros Fx St Pay M Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-Yuv w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\m=rank st).
eapply N.le_trans with(m:=YI(While e p)+(YI(While e p)+b)*rank s);[|unfold rank;nia].
refine(Ynt YI e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;reflexivity]].
intros st m v res u(Map&Sn& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(Qdl.lower_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
pose proof(Yary _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Yv9 w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YQ _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybk _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- unfold rank;rewrite(Yv9 w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Ycm F YI q k) ->count_quote price l e p=Some c ->
forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(framed n p)eqn:Fx;[|discriminate Q];destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M _ r t k E Nt W);intros w Wd.
pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.

 
Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkbN L m T n)n b[]))l e q) (YkbN L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Yds F(YaX m) ->List.Forall(row_fine F)T ->Ykba(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkbP F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkbN L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkbN L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
 
Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with
|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a
|Some o=>match YaX(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end
|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a
|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);
destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Yds F(YaX(fst a|+ (strlit f,rc o)))).
{ refine(YmM(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaX(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.


End Sound.
End QxR.

Module Qyc.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Import QxR.
Open Scope N_scope.
 
Fixpoint fills lo hi(l:list rng):bool:=match l with[]=>false|a::r=>andb(andb(fst a=?lo) (fst a<=?snd a)) (orb(hi<=?snd a) (fills(snd a+1)hi r))end.
Lemma Ykbh hi l:forall lo n,fills lo hi l=true ->lo<=n<=hi ->exists a,List.In a l/\inside a n.
Proof.
induction l as[|a r IH];intros lo n Q L;[discriminate Q|];cbn[fills]in Q;apply andb_true_iff in Q as[Q R];apply andb_true_iff in Q as[Q0 Q1];apply N.eqb_eq in Q0;pose proof(proj1(N.leb_le _ _)Q1)as Q2.
destruct(N.le_gt_cases n(snd a))as[Le|Gt].
- exists a;split;[left;reflexivity|];apply inside_of;lia.
- apply orb_true_iff in R as[R|R];[apply N.leb_le in R;lia|].
destruct(IH _ n R ltac:(lia))as(b&Ib&Hb);exists b;split;[right;exact Ib|exact Hb].
Qed.
Fixpoint merged(K:mlstring ->list rng ->option(N*rng))f pre(l:list rng):option(N*rng):=match l with[]=>None|a::r=>match K f(pre++[a])with None=>None
|Some(n,x)=>match r with[]=>Some(n,x)|_=>match merged K f pre r with Some(m,y)=>Some(N.max n m,join_rng x y)|None=>None end end end end.
Lemma Ykbi K f pre l n x:merged K f pre l=Some(n,x) ->forall a,List.In a l ->exists m y,K f(pre++[a])=Some(m,y) /\m<=n/\forall v,ranged y v ->ranged x v.
Proof.
revert n x;induction l as[|a r IH];intros n x Q b Ib;[destruct Ib|];cbn[merged]in Q;destruct(K f(pre++[a]))as[[m y]|]eqn:Ka;[|discriminate Q].
destruct r as[|c r].
- injection Q as<- <-;destruct Ib as[<-|[]];exists m,y;split;[exact Ka|split;[apply N.le_refl|exact(fun _ H=>H)]].
- destruct(merged K f pre(c::r))as[[m' y']|];[|discriminate Q];injection Q as<- <-;destruct Ib as[<-|Ib].
+exists m,y;split;[exact Ka|split;[apply N.le_max_l|intros v;apply join_left]].
+destruct(IH _ _ eq_refl b Ib)as(m0&y0&K0&L0&R0);exists m0,y0;split;[exact K0|split;[exact(N.le_trans _ _ _ L0(N.le_max_r _ _))|intros v H;apply join_right,R0,H]].
Qed.
Lemma Ykbj F K f pre l lo hi out:rows_ok K F ->fills lo hi l=true ->(lo<=?hi)=true ->merged K f pre l=Some out ->row_ok F f(pre++[(lo,hi)])out.
Proof.
intros Rk Fl Lh Q ps body sh D s vs M Loc Sh V r t k E Nt W;destruct out as[n x].
apply List.Forall2_app_inv_l in V as(v1&v2&V1&V2& ->);inversion V2 as[|a0 v l0 l1 Rv Nil];subst;inversion Nil;subst.
assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w]|?|? ?];try(destruct l as[|a l];[discriminate Fl|exists a;split;[left;reflexivity|exact I]]).
unfold ranged,inside in Rv;cbn[fst snd]in Rv;rewrite Lh in Rv;exact(Ykbh hi l lo(w2n w)Fl Rv). }
destruct In0 as(a&Ia&Ra);destruct(Ykbi K f pre l n x Q a Ia)as(m&y&Ka&Le&Rg).
destruct(Rk f(pre++[a]) (m,y)Ka ps body sh D s(v1++[v])M Loc Sh(List.Forall2_app V1(List.Forall2_cons _ _ Ra(List.Forall2_nil _)))r t k E Nt W)as[Lk Out].
cbn[fst snd]in*;split;[exact(N.le_trans _ _ _ Lk Le)|intros u Eu;exact(Rg u(Out u Eu))].
Qed.
Inductive order:=Do(x:step)|Merge(f:string) (pre:list rng) (lo hi:N) (l:list rng).
Definition Ykbk(L:list text) (a:state2) (o:order):state2:=match o with Do x=>take_cost L a x
|Merge f pre lo hi l=>if andb(fills lo hi l) (lo<=?hi)then match merged(known(fst a) (snd a)) (strlit f)pre l with Some out=>(fst a,(strlit f,(pre++[(lo,hi)],out))::snd a)|None=>a end else a end.
Lemma Ykbl F L a o:texts_ok F L ->good F a ->good F(Ykbk L a o).
Proof.
intros Ls G;destruct o as[x|f pre lo hi l];cbn[Ykbk];[exact(cost_good F L Ls a x G)|].
destruct(andb _ _)eqn:Ok;[|exact G];apply andb_true_iff in Ok as[Fl Lh];destruct(merged _ _ _ _)as[out|]eqn:Q;[|exact G].
destruct G as[Env All];split;[exact Env|constructor;[|exact All]].
exact(Ykbj F _ _ _ _ _ _ _(known_ok F(fst a) (snd a)Env All)Fl Lh Q).
Qed.
Theorem Ykbm F L xs a:texts_ok F L ->good F a ->good F(List.fold_left(Ykbk L)xs a).
Proof. intros Ls;revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(Ykbl F L a x Ls G))]. Qed.
End Qyc.

Module QdM8.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV Qqt Qa5U Qa2p Qa5S QhI QkL QXu QNi.
Open Scope N_scope.

 
Definition YHA:=Ykat|+ (strlit "bls_fp_inv_raw",YarC).
Lemma YUa {F}:@Yds F(YaX YHA).
Proof.
assert(D:FLOOKUP Yi(strlit "bls_fp_inv_raw")=Some([(strlit "a",YSq)],(Yar2,YSq)))by(vm_compute;reflexivity).
apply(@YmM F Ykat _ _ _ _ _ Ykau D).
intros s r t k M;exact(@YarB F _ checked_bls_inverse s M r t k).
Qed.
Definition Ykbn:list(nat*(mlstring*list rng)):=[(400%nat,(strlit "sha256_state_init",[top]));
(400%nat,(strlit "sha256_block",[top;top]));
(400%nat,(strlit "sha256_finish",[top;top]));
(400%nat,(strlit "sha256",[top;(48,48);top]));
(400%nat,(strlit "bls_fp_from_be48",[top]));
(400%nat,(strlit "bls_fp_lt_raw",[top;top]));
(400%nat,(strlit "mul64x64",[top;top]));
(400%nat,(strlit "bls_fp_sub_raw",[top;top]));
(400%nat,(strlit "bls_fp_mul",[top;top]));
(400%nat,(strlit "bls_fp_to_mont",[top]));
(400%nat,(strlit "bls_fp_decode64",[top;top]));
(400%nat,(strlit "bls_fp_is_zero",[top]));
(400%nat,(strlit "bls_fp_sqr",[top]));
(400%nat,(strlit "bls_fp_add_raw",[top;top]));
(400%nat,(strlit "bls_fp_add",[top;top]));
(400%nat,(strlit "bls_fp_eq",[top;top]));
(400%nat,(strlit "g1_on_curve",[top;top]));
(400%nat,(strlit "g1_decode",[top;top]));
(400%nat,(strlit "g1_copy",[top;top]));
(400%nat,(strlit "bls_fp_sub",[top;top]));
(400%nat,(strlit "g1_double",[top;top]));
(400%nat,(strlit "g1_set_inf",[top]));
(400%nat,(strlit "g1_add",[top;top;top]));
(400%nat,(strlit "bls_fp_inv",[top]));
(400%nat,(strlit "g1_normalize",[top;top]));
(400%nat,(strlit "bls_fp_from_mont",[top]));
(400%nat,(strlit "bls_fp_to_be48",[top;top]));
(400%nat,(strlit "bls_fp_encode64",[top;top]));
(400%nat,(strlit "g1_encode",[top;top]));
(400%nat,(strlit "bls_g1_add_exec",[top;top]));
(400%nat,(strlit "bls_g1_msm_discount",[top]));
(400%nat,(strlit "g1_mul",[top;top;top;(1,1)]));
(400%nat,(strlit "g1_mul",[top;top;top;(4,4)]));
(400%nat,(strlit "g1_is_inf",[top]));
(400%nat,(strlit "g1_subgroup_check",[top]));
(1%nat,(strlit "bls_g1_msm_exec",[top;top;top]));
(400%nat,(strlit "fp2_is_zero",[top]));
(400%nat,(strlit "fp2_set_zero",[top]));
(400%nat,(strlit "fp2_set_one",[top]));
(400%nat,(strlit "fp2_sqr",[top;top]));
(400%nat,(strlit "fp2_mul",[top;top;top]));
(400%nat,(strlit "fp2_add",[top;top;top]));
(400%nat,(strlit "fp2_eq",[top;top]));
(400%nat,(strlit "g2_on_curve",[top;top]));
(400%nat,(strlit "g2_decode",[top;top]));
(400%nat,(strlit "g2_is_inf",[top]));
(400%nat,(strlit "g2_copy",[top;top]));
(400%nat,(strlit "fp2_sub",[top;top;top]));
(400%nat,(strlit "fp2_copy",[top;top]));
(400%nat,(strlit "g2_double",[top;top]));
(400%nat,(strlit "g2_set_inf",[top]));
(400%nat,(strlit "g2_add",[top;top;top]));
(400%nat,(strlit "bls_fp_neg",[top]));
(400%nat,(strlit "fp2_inv",[top;top]));
(400%nat,(strlit "g2_normalize",[top;top]));
(400%nat,(strlit "g2_encode",[top;top]));
(400%nat,(strlit "bls_g2_add_exec",[top;top]));
(400%nat,(strlit "bls_g2_msm_discount",[top]));
(1000%nat,(strlit "g2_mul",[top;top;top;(4,4)]));
(1000%nat,(strlit "g2_mul",[top;top;top;(10,10)]));
(400%nat,(strlit "g2_subgroup_check",[top]));
(1%nat,(strlit "bls_g2_msm_exec",[top;top;top]));
(400%nat,(strlit "fp6_set_one",[top]));
(400%nat,(strlit "fp6_set_zero",[top]));
(400%nat,(strlit "fp12_set_one",[top]));
(400%nat,(strlit "fp2_mul_xi",[top;top]));
(400%nat,(strlit "fp6_mul",[top;top;top]));
(400%nat,(strlit "fp6_add",[top;top;top]));
(400%nat,(strlit "fp6_sub",[top;top;top]));
(400%nat,(strlit "fp6_mul_v",[top;top]));
(400%nat,(strlit "fp12_mul",[top;top;top]));
(400%nat,(strlit "fp2_neg",[top;top]));
(400%nat,(strlit "pair_doubling_step",[top;top]));
(400%nat,(strlit "fp2_scale",[top;top;top]));
(400%nat,(strlit "pair_ell",[top;top;top;top]));
(400%nat,(strlit "pair_addition_step",[top;top;top;top]));
(400%nat,(strlit "fp6_copy",[top;top]));
(400%nat,(strlit "fp6_neg",[top;top]));
(400%nat,(strlit "fp12_conj",[top;top]));
(400%nat,(strlit "pair_miller_loop",[top;top;top;top]));
(400%nat,(strlit "pair_accumulate",[top;top;top]));
(400%nat,(strlit "fp6_inv",[top;top]));
(400%nat,(strlit "fp12_inv",[top;top]));
(400%nat,(strlit "fp2_conj",[top;top]));
(400%nat,(strlit "fp12_frob",[top;top]));
(400%nat,(strlit "fp12_copy",[top;top]));
(400%nat,(strlit "fp12_pow_absx",[top;top]));
(400%nat,(strlit "fp12_exp_x",[top;top]));
(400%nat,(strlit "fp12_final_exp",[top;top]));
(400%nat,(strlit "fp12_is_one",[top]));
(1%nat,(strlit "bls_pairing_exec",[top;top;top]));
(400%nat,(strlit "bls_fp_pow",[top;top;(6,6)]));
(400%nat,(strlit "swu_sqrt_division_fp",[top;top]));
(400%nat,(strlit "bls_fp_sgn0",[top]));
(400%nat,(strlit "swu_g1",[top;top]));
(400%nat,(strlit "iso_horner_fp",[top;(11,11);top;top]));
(400%nat,(strlit "iso_horner_fp",[top;(12,12);top;top]));
(400%nat,(strlit "iso_horner_fp",[top;(16,16);top;top]));
(400%nat,(strlit "iso_map_g1",[top;top]));
(400%nat,(strlit "map_fp_to_g1",[top;top]));
(400%nat,(strlit "bls_map_fp_to_g1_exec",[top;top]));
(1000%nat,(strlit "fp2_pow",[top;top;top;(12,12)]));
(400%nat,(strlit "swu_sqrt_division_fp2",[top;top;top]));
(400%nat,(strlit "fp2_sgn0",[top]));
(400%nat,(strlit "swu_g2",[top;top]));
(400%nat,(strlit "iso_horner_fp2",[top;top;(4,4);top;top]));
(400%nat,(strlit "iso_map_g2",[top;top]));
(400%nat,(strlit "map_fp2_to_g2",[top;top]));
(400%nat,(strlit "bls_map_fp2_to_g2_exec",[top;top]));
(400%nat,(strlit "bls_fp_is_high",[top]));
(400%nat,(strlit "kzg_decompress_g1",[top;top]));
(400%nat,(strlit "kzg_load_g1",[top;top]));
(400%nat,(strlit "kzg_neg_scalar",[top;top]));
(400%nat,(strlit "g2_neg",[top;top]));
(400%nat,(strlit "kzg_verify",[top;top;top;top]));
(400%nat,(strlit "kzg_point_evaluation_exec",[top;top]))].
Definition YJc:list row:=Eval vm_compute in List.fold_left(Ykav YHA)Ykbn Ykax.
Lemma Ykbo:list_eqb Ykaz(List.fold_left(Ykav YHA)Ykbn Ykax)YJc=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma curve_checked:List.fold_left(Ykav YHA)Ykbn Ykax=YJc.
Proof. exact(Ykb1 _ row_same _ _ Ykbo). Qed.
Theorem YVO {F}:List.Forall(row_fine F)YJc.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (Ykb5 YHA Ykbn YUa Ykax Ykb6)_ curve_checked). Qed.
Lemma Ykbp {F} p n:match record_body YHA YJc 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Ycm F YI p n.
Proof.
destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ YUa YVO) (YkXc F _ _ 400 YUa YVO)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End QdM8.

Module QdM9.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbW Qat QN QT QQ QbS QcV Qqt QkL QXu QNi.
Open Scope N_scope.

 




Definition Ykbq:N:=97357413.
Theorem Ykbr {F}:@Ycm F YI(Yh guestFn_pre_alt_bn128_add)Ykbq.
Proof. refine(Ykb7 F Ykax _ _ Ykb6 _);vm_cast_no_check(eq_refl true). Qed.
Definition Ykbs:N:=237851970.
Theorem Ykbt {F}:@Ycm F YI(Yh guestFn_pre_alt_bn128_mul)Ykbs.
Proof. refine(Ykb7 F Ykax _ _ Ykb6 _);vm_cast_no_check(eq_refl true). Qed.
 
End QdM9.

Module QdMA.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbW Qat QN QT QQ QbS QcV Qqt QkL QXu QNi QdM8 QdM9.
Open Scope N_scope.

 
Definition Ykbu:N:=325676997.
Theorem Ykbv {F}:@Ycm F YI(Yh guestFn_pre_bls_g1_add)Ykbu.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykbw:N:=27516779231976984.
Theorem Ykbx {F}:@Ycm F YI(Yh guestFn_pre_bls_g1_msm)Ykbw.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykby:N:=326244772.
Theorem Ykbz {F}:@Ycm F YI(Yh guestFn_pre_bls_g2_add)Ykby.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc0:N:=44941879462507839.
Theorem Ykc1 {F}:@Ycm F YI(Yh guestFn_pre_bls_g2_msm)Ykc0.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc2:N:=88251401443984480.
Theorem Ykc3 {F}:@Ycm F YI(Yh guestFn_pre_bls_pairing)Ykc2.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc4:N:=349605277.
Theorem Ykc5 {F}:@Ycm F YI(Yh guestFn_pre_bls_map_fp_to_g1)Ykc4.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc6:N:=876196812.
Theorem Ykc7 {F}:@Ycm F YI(Yh guestFn_pre_bls_map_fp2_to_g2)Ykc6.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc8:N:=2797778455.
Theorem Ykc9 {F}:@Ycm F YI(Yh guestFn_pre_kzg_point_evaluation)Ykc8.
Proof. apply Ykbp;vm_cast_no_check(eq_refl true). Qed.
 
End QdMA.

Module QdMB.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e Qa6g Qa6U QB7 Qav QSH.
Import Parameters SourceSemantics.

Import alignment.
Import Qit QaA4 Qa6V Qvk QaK QaJJ QtD QaJL QaJK Qae QZ QaJM QaA1.
Open Scope N_scope.
 
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YkcA:=46612724385215.
Definition YkcB:=YI YMk+(YI YMk+(before+YkcA))*14.
Hypothesis Before:@Ycm F YI(before_mark YazN YD6)before.
Hypothesis Finish:@Ycm F YI Yb3g finish.
Hypothesis Start:@Ycm F YI(before_mark Yb3e Qa6D.inverse_body)start.
Local Opaque YD6 YKa YaX YCP source_work evaluate.
Lemma YkcC(s t:state 64 F)r k:mapped s ->YbOx s ->
evaluate(YD6,s)=(r,t) ->r<>Some TimeOut ->source_work YI YD6 s=Some k ->k<=before+YkcA.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3Q _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YkcA;lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaN YI YKa u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbOy _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YbPL u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YkcA;lia.
Qed.
Lemma YkcD(s t:state 64 F)r k:mapped s ->YbPP s ->
evaluate(YMk,s)=(r,t) ->r<>Some TimeOut ->source_work YI YMk s=Some k ->k<=YkcB.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPP st/\n=1+YVW st).
assert(B:k<=YI YMk+(YI YMk+(before+YkcA))*(1+YVW s)).
{ eapply(Ynt YI YazJ YD6 inv(before+YkcA));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcA4 _ _ _ _ _ _ _ Init)as At.
assert(A:YbOx(dec_clock st))by(apply YbPQ;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YkcC(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb02 _ _ _ Run)].
exists(1+YVW u);split.
- pose proof(YbPN(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YVW(dec_clock st)=YVW st).
{ unfold YVW;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YaiO;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YQ _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPS(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YkcB;pose proof(YazL s);nia.
Qed.
Local Opaque YMk Yb3g.
Lemma YkcE(s t:state 64 F)r k:mapped s ->YbPP s ->
evaluate(Yb3f,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb3f s=Some k ->
k<=1+YkcB+finish.
Proof.
intros M I E NT W;rewrite Yb3h in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(YMk,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaN YI YMk s)as(j&J).
pose proof(YkcD _ _ _ _ M I Loop NT J);rewrite<-!Ybb,J in W;injection W as<-;change(1+j<=1+YkcB+finish);lia.
- destruct(YaN YI YMk s)as(j&J).
pose proof(YkcD _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaN YI Yb3g mid)as(h&H).
pose proof(Finish mid r t h
(YQ _ _ _ _ Loop M)E NT H).
rewrite<-!Ybb,J,H in W;injection W as<-;change(1+(j+h)<=1+YkcB+finish);lia.
Qed.
Theorem YkcF(s t:state 64 F)r k:
mapped s ->YcA7 s ->evaluate(Qa6D.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Qa6D.inverse_body s=Some k ->k+1<=start+(1+YkcB+finish).
Proof.
intros M Init E NT W;exact(Yb3d _ _ _ _ start(1+YkcB+finish)s r t k Yb3i Start ltac:(lia)
(fun u P Mu r' t' j=>YkcE u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YkcG(s t:state 64 F)r k:
mapped s ->evaluate(Qa6D.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Qa6D.inverse_body s=Some k ->k+1<=start+(1+YkcB+finish).
Proof.
intros M E NT W;apply(YkcF s t r k M);try assumption.
intros u Path;destruct(YcAF s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YPZ List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbPV st u hp Map Ptr Init)as Dom.
assert(Space:Yb2u hp).
{ split;[exact(proj1(YB5 _ Dom))|split;[rewrite(YcAH hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YLF hp Dom)]]. }
refine(YcA9 u hp _ Space(Yb3m st u hp(YcAJ st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YR6 _ _ _ _ _ Init _ _(reached_root Yb2x st))).
Qed.
End Sharp.
End QdMB.

Module QdMC.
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


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL.

Open Scope N_scope.
Import QcV Qa5U QdM5 Qpw.
Local Opaque evaluate source_work.

Import Qbr Qa6B Qa3d Qa6A Qa6D Qa6f QSH QdMB.
 
Definition YkcH:list step:=[Row 40 "is_zero_bytes" [top;(0,32)];Row 40 "fq_poly_deg" [top;(0,13)];Row 420 "memzero" [top;(0,416)];Row 420 "memzero" [top;(0,384)];Row 420 "memcpy" [top;top;(0,416)];Row 420 "memcpy" [top;top;(0,384)]].
Definition YkcI:state2:=List.fold_left(take trial_text)YkcH(YKN,[]).
Definition YkcJ n p:=option_map rc(plan_price trial_text YkcI n p[]).

Definition before_price:N:=96977246.
Definition finish_price:N:=97006425.
Definition start_price:N:=55499.
Lemma YkcK F:good F YkcI.
Proof. unfold YkcI;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarT F)|constructor]. Qed.
Example straight_checked:(YkcJ 420(before_mark YazN YD6),YkcJ 420 Yb3g,YkcJ 420(before_mark Yb3e Qa6D.inverse_body))=(Some before_price,Some finish_price,Some start_price).
Proof. vm_compute;reflexivity. Qed.
Definition YkcL:N:=Eval vm_compute in start_price+(1+YkcB before_price+finish_price).
Section Sound.
Context {F:Type}.
Local Opaque YKN YaX YkcI.
Lemma YkcM n p c:YkcJ n p=Some c ->@Ycm F YI p c.
Proof.
unfold YkcJ,plan_price;destruct(price _ _ n p[])as[o|]eqn:B;intros[= <-]s r t k M E Nt W.
destruct(YkcK F)as[Env All].
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Theorem YkcN:@Ycm F YI(Yh guestFn_fq12_inv)YkcL.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YkcG before_price finish_price start_price(YkcM _ _ _ A) (YkcM _ _ _ C) (YkcM _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YkcB before_price+finish_price))with YkcL in L;lia.
Qed.
End Sound.
End QdMC.

Module QdMD.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV Qqt Qa5U QdM4 QhL QoW QhI QkL QXu QNi QdMC.
Open Scope N_scope.

 
Definition fast_table:=Ykat|+ (strlit "fq12_inv",YkcL).
Lemma YkcO {F}:@Yds F(YaX fast_table).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(YmM _ _ _ _ _ _ Ykau D YkcN).
Qed.
Definition YkcP:list row:=Eval vm_compute in List.fold_left(Ykav fast_table)Ykaw([]:list row).
Lemma YkcQ:list_eqb Ykaz(List.fold_left(Ykav fast_table)Ykaw[])YkcP=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma fast_checked:List.fold_left(Ykav fast_table)Ykaw[]=YkcP.
Proof. exact(Ykb1 _ row_same _ _ YkcQ). Qed.
Theorem YkcR {F}:List.Forall(row_fine F)YkcP.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (Ykb5 fast_table Ykaw YkcO[] (List.Forall_nil _))_ fast_checked). Qed.
Lemma YkcS {F} m T p n:@Yds F(YaX m) ->List.Forall(row_fine F)T ->
match record_body m T 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Ycm F YI p n.
Proof.
intros Env All;destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ Env All) (YkXc F _ _ 400 Env All)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Definition YkcT:N:=1464665194170740573.
Lemma YkcU:match record_body fast_table YkcP 400(Yh guestFn_pre_alt_bn128_pairing_check) []with Some o=>rc o=?YkcT|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem YkcV {F}:@Ycm F YI(Yh guestFn_pre_alt_bn128_pairing_check)YkcT.
Proof. exact(YkcS fast_table YkcP(Yh guestFn_pre_alt_bn128_pairing_check)YkcT YkcO YkcR YkcU). Qed.
End QdMD.

Module QdME.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 Qa1W QdLL QbS Qa1R QdLM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Local Transparent Yi guestAst.
Lemma mod_decl:YlI(strlit "u256_mod") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_u256_mod)quad.
Proof. look_up. Qed.
Lemma YkcW:YlI(strlit "u256_mulmod") [(strlit "a",quad);(strlit "b",quad);(strlit "m",quad)] (Yh guestFn_u256_mulmod)quad.
Proof. look_up. Qed.


Lemma field_decl:YlI(strlit "fn_mul") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_fn_mul)quad.
Proof. look_up. Qed.
Lemma YkcX:YlI(strlit "mul64x64") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_mul64x64) (Comb[One;One]).
Proof. look_up. Qed.
Lemma full_decl:YlI(strlit "u256_mul_full") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. look_up. Qed.
Lemma YkcY:YlI(strlit "u256_add_carry") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_u256_add_carry) (Comb[One;One;One;One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
 
Definition YkcZ:spec:=fun vs w kx kr=>(forall k,k<=YkQh ->kx k) /\([One;One;quad]=List.map(shape_of(a:=64))vs ->tracked YkQe YkQh(fun _ _ _ _=>True)vs w kx kr).
Lemma Ykca F:@spec_ok F(strlit "digits_divmod")YkcZ.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&H);refine(YkQi F ps body sh D s w vs kx kr M W L Sh(H _)).
pose proof YkQY as E;unfold YlI in E;rewrite E in D;injection D as<- _ _;exact Sh.
Qed.
Definition mod_price:N:=YkQl+100.
Theorem Ykcb F:@Ycm F YI(Yh guestFn_u256_mod)mod_price.
Proof.
refine(Ytw F[(strlit "u256_divmod",Ygo YkQl)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(Yy1 F _ _ _ _ _ YkQc(word_work F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_mod;cbn[Yh body].
wwalk;unfold after,mod_price in*;try lia.
Qed.
Definition mod_table:specs:=[(strlit "digits_divmod",YkcZ);(strlit "u256_mod",Ygo mod_price);(strlit "u256_to_digits",Ygo 200);
(strlit "mul64x64",Ygo 200);(strlit "u256_mul_full",Ygo 5000);(strlit "u256_add_carry",Ygo 500)].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[apply Ykca|apply specs_cons;[exact(Yy1 F _ _ _ _ _ mod_decl(Ykcb F))|]].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _ YkQC);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YkcX);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ full_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YkcY);[vm_compute;reflexivity|vm_compute;discriminate]|apply specs_nil].
Qed.
Definition Ykcc:N:=mod_price+20000.
Ltac fin4 H:=try(apply H;unfold after,Ykcc,mod_price,YkQl,YkQh,YTg,round_price in*;lia).
Lemma third_quad(x y z:panSem.v 64):[One;One;quad]=List.map(shape_of(a:=64)) [x;y;z] ->quad=shape_of z.
Proof. intro S;cbn[List.map]in S;exact(f_equal(fun l=>match l with[_;_;q]=>q|_=>One end)S). Qed.
Lemma nonzero_quad(a b c d:word 64):(if word_cmp Equal(word_or a(word_or b(word_or c(word_or d(n2w 0))))) (n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->~(a=n2w 0/\b=n2w 0/\c=n2w 0/\d=n2w 0).
Proof. intros E(-> & -> & -> & ->);vm_compute in E;discriminate E. Qed.
Ltac nonzero:=match goal with|- four(panSem.RStruct[panSem.Val(Word ?a);_;_;_])_=>match goal with E:(if word_cmp Equal(word_or a(word_or ?b(word_or ?c(word_or ?d _))))_ then _ else _)=_|- _=>exact(nonzero_quad a b c d E)end end.
Ltac modulus:=match goal with
|Bad:quad<>_|- YkcZ _ _ _ _=>split;[|let S:=fresh "Shp" in intro S;exfalso;exact(Bad(third_quad _ _ _ S))]
| |- YkcZ _ _ _ _=>split;[|intros _;split;[split;[vm_compute;discriminate|]|split]]end.
Theorem Ykcd F:@Ycm F YI(Yh guestFn_u256_mulmod)Ykcc.
Proof.
refine(Ytw F mod_table 40 _[strlit "a";strlit "b";strlit "m"]_(mod_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Ykcc);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Ykcc).
assert(Hx:forall k,k<=Ykcc ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Ykcc ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Ykcc)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_mulmod,mod_table;cbn[Yh body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0&m1&m2&m3& ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Theorem Ykce F:@Ycm F YI(Yh guestFn_u256_addmod)Ykcc.
Proof.
refine(Ytw F mod_table 40 _[strlit "a";strlit "b";strlit "m"]_(mod_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Ykcc);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Ykcc).
assert(Hx:forall k,k<=Ykcc ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Ykcc ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Ykcc)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_addmod,mod_table;cbn[Yh body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0&m1&m2&m3& ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Definition Ykcf:N:=Ykcc+100.
Theorem Ykcg F:@Ycm F YI(Yh guestFn_fn_mul)Ykcf.
Proof.
refine(Ytw F[(strlit "u256_mulmod",Ygo Ykcc)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(Yy1 F _ _ _ _ _ YkcW(Ykcd F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_fn_mul;cbn[Yh body].
wwalk;unfold after,Ykcf in*;try lia.
Qed.
End QdME.

Module QdMF.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Local Transparent Yi guestAst.
Lemma shift_decl:YlI(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:YlI(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512/\l=upd x(ValWord(n2w i))E/\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m/\l=upd x(ValWord(n2w i))E/\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply Yvp in G;cbn[word_cmp]in G;rewrite YqR,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32/\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply Yvp in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as ->by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite<-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite YqR in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YkQD ?v|- _=>destruct H as(? & ? & -> & ?)end.
Ltac open_tracked:=match goal with|- tracked _ _ _ _ _ _ _=>refine(conj _(conj _ _));cbv beta;[try exact I| |]end.
Definition big_round:N:=257698200000.  
Definition big_price:N:=513*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in*;lia).
Ltac fields:=progress(repeat match goal with|-context[EL ?i(?x::?l)]=>let v:=eval lazy in(EL i(x::l))in change(EL i(x::l))with v end);cbv iota beta.
Section Steps.
Variables(T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T(goes T d)p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T(Datatypes.S d)p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w(after a(pcost(Seq p q)))kx kb(fun l w a=>kept q l w a kx kb kn kr)kr ->kept(Seq p q)e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx(after a(pcost(Dec x sh t q))) ->
ev e w t(fun v=>kept q((x,v)::e)w(after a(pcost(Dec x sh t q)))kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) ->kept(Dec x sh t q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx(after a(pcost(If t p q))) ->
ev e w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept p e w(after a(pcost(If t p q)))kx kb kn kr) /\(c=n2w 0 ->kept q e w(after a(pcost(If t p q)))kx kb kn kr))) ->kept(If t p q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T(goes T d)p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a(kx:N ->Prop) (kn:env ->world ->N ->Prop)kr:kx(after a(pcost(While t q))) ->
ev l w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept q l w(after a(pcost(While t q)))kx kn I kr) /\(c=n2w 0 ->kn l w(after a(pcost(While t q)))))) ->turn T(goes T d)t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in*;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with
| |- goes _ _(While _ _)_ _ _ _ _ _ _=>fail
| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|]
| |- kept _ _(While _ _)_ _ _ _ _ _ _=>apply kept_open;cbn[vc]
| |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with|-context[(n2w ?i-n2w 1)%w]=>rewrite(YkQG i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with|- _/\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n/\w2n n<=w2n m/\w2n m<=512|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000(fun _ _ v _=>YkQD v));(strlit "nlz32",Ygo 200)].
Lemma fixed_low F f n m ps body sh:YlI f ps body sh ->YamQ f=Some m ->m<=n ->@spec_ok F f(Ygo n).
Proof.
intros D P Le;refine(Yy1 F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@YamR F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YkQI|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w(i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]end.
Theorem big_spec F:@spec_ok F(strlit "bn_divmnu") (tracked big_args big_price(fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _(big_table_ok F)big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[q]|?|? ?] [|[[r]|?|? ?] [|[[u]|?|? ?] [|[[m]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|[[un]|?|? ?] [|[[vn]|?|? ?] [|? ?]]]]]]]]];try discriminate Sh;clear Sh;destruct Few as(N1&NM&Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
- lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u1 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear i Le a Pay;intros l u2 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(down_with l(strlit "j") (strlit "i")big_round(513*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=513*big_round+130000)by(unfold big_round in*;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in*;lia).
lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;
first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32|-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh&rh&g&Small& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try match goal with
|L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;
do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in*;cbv iota in*;lia
| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in*;lia]end.
 
all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(up_state l(strlit "j")513 60(513*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(up_state l(strlit "i")n 100(513*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
Qed.
End QdMF.

Module QdMG.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Definition row_spec(args:list rng) (c:N) (out:rng):spec:=fun vs w kx kr=>List.Forall2 ranged args vs/\(forall k,k<=c ->kx k) /\forall v w' k,k<=c ->ranged out v ->kr v w' k.
Lemma Ykch F f args c out:row_ok F f args(c,out) ->@spec_ok F f(row_spec args c out).
Proof.
intros R ps body sh D s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
destruct(R ps body sh D s vs M L Sh A r t k E Nt K)as[Le Out];cbn[fst snd]in Le,Out.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|exact(Hr _ _ _ Le(Out _ eq_refl))].
Qed.
Lemma Ykci F f args c out:@spec_ok F f(row_spec args c out) ->row_ok F f args(c,out).
Proof.
intros R ps body sh D s vs M L Sh A r t k E Nt K;cbn[fst snd].
pose proof(R ps body sh D s _ vs(fun k=>k<=c) (fun v _ k=>k<=c/\ranged out v)M(YLY F s)L Sh(conj A(conj(fun k H=>H) (fun v _ k H O=>conj H O)))r t k E Nt K)as Q.
destruct r as[[]|];try(split;[exact Q|intros v1 X;discriminate X]).
destruct Q as(w' &_&Le&O);split;[exact Le|intros v0 X;injection X as<-;exact O].
Qed.
 
Definition length_state:state2:=take trial_text(YKN,[]) (Row 600 "digits_len" [top;(0,512)]).
Lemma Ykcj F:good F(YKN,[]).
Proof. split;[exact(@YarT F)|constructor]. Qed.
Lemma Ykck F:good F length_state.
Proof. unfold length_state;apply take_good;[apply trial_text_ok|apply Ykcj]. Qed.
Definition length_price:N:=11271.
Example Ykcl:snd length_state=[(strlit "digits_len",([top;(0,512)],(length_price,(0,512))))].
Proof. vm_compute;reflexivity. Qed.
Definition copy_price:N:=Eval vm_compute in match YaX YKN(strlit "memcpy")with Some n=>n|None=>0 end.
Definition clear_price:N:=Eval vm_compute in match YaX YKN(strlit "memzero")with Some n=>n|None=>0 end.
Example leaves_checked:(YaX YKN(strlit "memcpy"),YaX YKN(strlit "memzero"))=(Some copy_price,Some clear_price).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma Ykcm:YlI(strlit "bn_mod") [(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "r",One);(strlit "q",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_mod)One.
Proof. look_up. Qed.
Lemma copy_decl:YlI(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yh guestFn_memcpy)One.
Proof. look_up. Qed.
Lemma Ykcn:YlI(strlit "memzero") [(strlit "dst",One);(strlit "n",One)] (Yh guestFn_memzero)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst YKN YaX length_state.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,512)]length_price(0,512));(strlit "memcpy",Ygo copy_price);(strlit "memzero",Ygo clear_price);
(strlit "bn_divmnu",tracked big_args big_price(fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec|apply specs_nil]]]].
- pose proof(proj2(Ykck F))as R;rewrite Ykcl in R;exact(Ykch F _ _ _ _(List.Forall_inv R)).
- refine(Yy1 F _ _ _ _ _ copy_decl _);exact(@YarT F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(Yy1 F _ _ _ _ _ Ykcn _);exact(@YarT F _ _ _ _ _ Ykcn(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=big_price+copy_price+clear_price+length_price+1000.
Definition mod_args:list rng:=[top;(0,512);top;(1,512);top;top;top;top].
Lemma Ykco a b n:inside(a,b)n ->a<=b ->a<=n<=b.
Proof. unfold inside;cbn[fst snd];intros H L;destruct(N.leb_spec a b);[exact H|lia]. Qed.
End QdMG.

Module QdMH.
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
Local Opaque evaluate Yi guestAst source_work YKN YaX length_state.

 
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)Ykcm eq_refl).
intros vs w kx kr Sh(A&Hx&Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u&v1& -> &S1);destruct(next_word _ _ S1)as(m&v2& -> &S2);destruct(next_word _ _ S2)as(v&v3& -> &S3);
destruct(next_word _ _ S3)as(n&v4& -> &S4);destruct(next_word _ _ S4)as(r&v5& -> &S5);destruct(next_word _ _ S5)as(q&v6& -> &S6);
destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply Ykco in M1;[|lia];apply Ykco in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yh body].
Ltac guards:=match goal with|- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in*;lia|apply Hr;unfold after,mod_price in*;lia].
Ltac value:=match goal with|- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate]
|H:ranged(0,512) (panSem.Val(Word _)) |- _=>apply Ykco in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
 
match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0|- big_args _ _=>apply YAu in L;cbn[word_cmp]in L;rewrite YqR in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(Ykci F _ _ _ _(bn_mod_spec F)). Qed.
Definition sharp_plan:list step:=[Row 2 "bit_length64" [top];Row 10 "u256_bit_length" [top];Row 2 "bit_length64" [(1,255)];Row 40 "u256_from_be" [top;(0,32)];Row 10 "min" [(32,32);(0,1024)];Row 1100 "be_top_bit" [top;(0,1024)];Row 10 "max" [(0,512);(0,512)];
Row 600 "digits_len" [top;(0,256)];Row 1100 "bn_from_be" [top;(0,1024);top];Row 1100 "bn_mul" [top;(0,256);top;(0,256);top];Row 1100 "bn_to_be" [top;(0,256);top;(0,1024)];
Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,1024);top];Sink 2 "pre_modexp"].
Definition sharp_state:state2:=List.fold_left(take trial_text)sharp_plan(YKN,[mod_row]).
Definition Ykcp:N:=2270977039220978350.
Example sharp_checked:YaX(fst sharp_state) (strlit "pre_modexp")=Some Ykcp.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma Ykcq:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem Ykcr {F}:@Ycm F YI(Yh guestFn_pre_modexp)Ykcp.
Proof.
assert(G:good F sharp_state).
{ unfold sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarT F)|constructor;[exact(mod_row_fine F)|constructor]]. }
exact(proj1 G _ _ _ _ _ Ykcq sharp_checked).
Qed.
End QdMH.

Module QdMI.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbW Qa5K Qa2s Qa21 QdY Qi0 Qyf QmM.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition low_carry(w:word 64):Prop:=w2n w<2^32.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-2^32<=w2n w.
Lemma Ykcs a b:a<=N.lor a b.
Proof. apply N.ldiff_le;apply N.bits_inj;intro n;rewrite N.ldiff_spec,N.lor_spec,N.bits_0;destruct(N.testbit a n),(N.testbit b n);reflexivity. Qed.
Lemma Ykct(w:word 64):small_carry(word_asr w 32).
Proof.
assert(L:w2n(word_lsr w 32)<2^32).
{ pose proof(w2n_lt w)as B;change(dimword 64)with(2^64)in B;rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(2^32*2^32)with(2^64);exact B. }
unfold word_asr;destruct(word_msb w);[right|left;exact L].
rewrite YkbQ;change(w2n(word_lsl word_T(dimindex 64-N.min 32(dimindex 64)):word 64))with(2^64-2^32);apply Ykcs.
Qed.
Section Loops.
Context {F:Type}.
 
Definition held neg(s:state 64 F)n:=mapped s/\exists a b c d w,Yik s r_key[a;b;c;d] /\Ya s c_key w/\n=1+Y4Q neg w(limbs_value[a;b;c;d]).
Lemma Ykcu neg(s u:state 64 F)n v:held neg s n ->eval s(YXa neg)=Some(ValWord v) ->v<>n2w 0 ->evaluate(YFS neg,dec_clock s)=(None,u) ->exists m,m<n/\held neg u m.
Proof.
intros(M&a&b&c&d&cw&R&C& ->)G Nz E;destruct(Yaq9 _ _ _ G Nz)as(w&W&Pos).
assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yik u r_key[i;j;k';l] /\Ya u c_key w' /\Y4Q neg w' (limbs_value[i;j;k';l])<Y4Q neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yaq2(dec_clock s)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yaq5(dec_clock s)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt);exists(1+Y4Q neg w' (limbs_value[i;j;k';l]));split;[lia|].
split;[exact(YQ _ _ _ _ E(M:mapped(dec_clock s)))|do 5 eexists;eauto].
Qed.
Lemma Ykcv neg price n(s:state 64 F)r t k:@Ycm F YI(YFS neg)price ->held neg s n ->
let loop:=While(YXa neg) (YFS neg)in evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
k<=YI loop+(YI loop+price)*n.
Proof.
intros Paid H loop E Ok W;refine(Ynt YI _ _(held neg)price _ n s r t H E Ok k W).
intros st m v out u I G Nz Clock Run Good;split;[intro h;exact(Paid(dec_clock st)out u h(proj1 I)Run Good)|].
destruct out as[out|].
- destruct out;try(destruct I as(_&a&b&c&d&w&_&_& ->);lia).
exfalso;apply(YEd(YFS neg)ltac:(destruct neg;reflexivity)_ _ Run).
- exact(Ykcu neg st u m v I G Nz Run).
Qed.
 
Lemma Ykcw(s:state 64 F)w:Ya s c_key w ->eval s(YXa true)=Some(ValWord(if 2^63<=?w2n w then n2w 1 else n2w 0)).
Proof.
intro C;cbn[YXa eval];unfold Ya in C;rewrite C;change(Some(ValWord(if word_lt w(n2w 0)then n2w 1 else n2w 0))=Some(ValWord(if 2^63<=?w2n w then n2w 1 else n2w 0:word 64))).
assert(L:word_lt w(n2w 0)=(2^63<=?w2n w)).
{ pose proof(WORD_LT w(n2w 0))as L;rewrite !word_msb_w2n in L;change(INT_MIN 64)with(2^63)in L;change(w2n(n2w 0:word 64))with 0 in L;change(2^63<=?0)with false in L.
destruct(2^63<=?w2n w),(word_lt w(n2w 0));try reflexivity;exfalso.
- assert(X:false=true)by(apply(proj2 L);right;split;[reflexivity|intro H;discriminate H]);discriminate X.
- destruct(proj1 L eq_refl)as[(_&H)|(H&_)];[lia|discriminate H]. }
rewrite L;destruct(2^63<=?w2n w);reflexivity.
Qed.
Lemma Ykcx neg(s t:state 64 F):evaluate(YFS neg,s)<>(Some panSem.Break,t).
Proof.
assert(Call0:forall dst f args(s0 t0:state 64 F),evaluate(panLang.Call(Some(dst,None))f args,s0)<>(Some panSem.Break,t0)).
{ intros dst f args s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct dst as[[k x]|];[destruct(is_valid_value _ _ _ _)|];discriminate E. }
assert(Set0:forall k x e(s0 t0:state 64 F),evaluate(Assign k x e,s0)<>(Some panSem.Break,t0)).
{ intros k x e s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s0 e);[destruct(is_valid_value _ _ _ _)|];discriminate E. }
assert(Seq0:forall p q,(forall s0 t0:state 64 F,evaluate(p,s0)<>(Some panSem.Break,t0)) ->(forall s0 t0:state 64 F,evaluate(q,s0)<>(Some panSem.Break,t0)) ->forall s0 t0:state 64 F,evaluate(Seq p q,s0)<>(Some panSem.Break,t0)).
{ intros p q P Q s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p,s0))as[[r|]u]eqn:Ep;[injection E as ->_;exact(P _ _ Ep)|exact(Q _ _ E)]. }
assert(Dec0:forall x sh f args q,(forall s0 t0:state 64 F,evaluate(q,s0)<>(Some panSem.Break,t0)) ->forall s0 t0:state 64 F,evaluate(DecCall x sh f args q,s0)<>(Some panSem.Break,t0)).
{ intros x sh f args q Q s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(q,_))as[o z]eqn:Eq;injection E as ->_;exact(Q _ _ Eq). }
destruct neg;apply Dec0;repeat first[apply Seq0|apply Call0|apply Set0].
Qed.
 
Lemma Ykcy neg:forall n(s t:state 64 F),held neg s n ->evaluate(While(YXa neg) (YFS neg),s)=(None,t) ->
exists m,m<=n/\held neg t m/\eval t(YXa neg)=Some(ValWord(n2w 0)).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t H E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s(YXa neg))as[[[w]|?|? ?]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
{ apply bool_decide_spec in Z;subst w;injection E as<-;exists n;split;[apply N.le_refl|split;assumption]. }
assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
destruct(clock s=?0);[discriminate E|].
destruct(evaluate(YFS neg,dec_clock s))as[[r|]u]eqn:Run;[destruct r;try discriminate E|].
- exfalso;exact(Ykcx neg _ _ Run).
- exfalso;exact(YEd(YFS neg)ltac:(destruct neg;reflexivity)_ _ Run).
- destruct(Ykcu neg s u n w H G Nz Run)as(m&Lt&Hm);destruct(IH m Lt u t Hm E)as(m' &Le&Ht&Gt);exists m';split;[lia|split;assumption].
Qed.
Definition carry_rounds:N:=2*2^32+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Ycm F YI(YFS true)p1 ->@Ycm F YI(YFS false)p2 ->@Ycm F YI rest p3 ->
mapped s ->Yik s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->
let L1:=While(YXa true) (YFS true)in let L2:=While(YXa false) (YFS false)in let q:=Seq L1(Seq L2 rest)in
forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->
k<=2+(YI L1+(YI L1+p1)*carry_rounds)+(YI L2+(YI L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YI L1 s=Some j ->j<=YI L1+(YI L1+p1)*carry_rounds/\
(r1=None ->mapped u/\exists a' b' c' d' w',Yik u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<2^32)).
{ intros r1 u j E1 N1 W1;pose proof(Ykcw s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=2^32)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y4Q true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y4Q true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y4Q,carry_rounds,YaQC;destruct(_<? _);lia).
split;[pose proof(Ykcv true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(Ykcy true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(Ykcw u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y4Q,debt in Le;change radix with(2^64)in Le;unfold YaQC in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite Ybb in W1;cbn[work_layer]in W1;unfold Yao in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?Ybb in W;destruct(YaN YI L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaN YI(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite Ybb in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YI L2+(YI L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(QxH.YGU L2 rest(YI L2+(YI L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y4Q false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y4Q false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y4Q,carry_rounds,YaQD;destruct(_<? _);lia).
pose proof(Ykcv false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition Ykcz es rest:prog 64:=Seq(Assign Local c_key(panLang.Shift ast.Asr(Var Local(strlit "col")) (panLang.Const(n2w 32))))
(Dec r_key Yg9(panLang.RStruct es) (Seq(While(YXa true) (YFS true)) (Seq(While(YXa false) (YFS false))rest))).
Definition Ykd0 es rest:=match Ykcz es rest with Seq a d=>1+YI a+YI d|_=>0 end.
Definition loops_cost p1 p2 p3:=2+(YI(While(YXa true) (YFS true))+(YI(While(YXa true) (YFS true))+p1)*carry_rounds)
+(YI(While(YXa false) (YFS false))+(YI(While(YXa false) (YFS false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Ycm F YI(YFS true)p1 ->@Ycm F YI(YFS false)p2 ->@Ycm F YI rest p3 ->
@Ycm F YI(Ykcz es rest) (Ykd0 es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s r t k M E Nt W;unfold Ykcz in E,W;set(q:=Seq(While(YXa true) (YFS true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yg9(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YI A s=Some x/\x=YI A)by(destruct(YaN YI A s)as[x X];exists x;split;[exact X|];rewrite Ybb in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite Ybb in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaN YI D u)as[d Hd];assert(Kj:k=1+(YI A+d)).
{ pose proof Hd as Hd';rewrite Ybb in Hd';rewrite X' in W;assert(Ww:YjB(YI(Seq A D)) (Yp7(Some(YI A)) (work_layer YI(source_work YI)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YI D+loops_cost p1 p2 p3);[|change(Ykd0 es rest)with(1+YI A+YI D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply QkL.paid_eq in Hd;change(YI(Dec r_key Yg9(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yg9=shape_of v))eqn:Sv;[|injection E as<- <-;apply QkL.paid_eq in Hd;change(YI(Dec r_key Yg9(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(QhL.YIP v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,QeY.quad a b c d0))u)with(set_var r_key(QeY.quad a b c d0)u)in E,Hd;
destruct(evaluate(q,set_var r_key(QeY.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaN YI q(set_var r_key(QeY.quad a b c d0)u))as[h Hh].
assert(Kh:d=YI D+h)by(pose proof Hh as Hh';rewrite Ybb in Hh';rewrite Hh' in Hd;apply QkL.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(Ykct w)o z h Eq Nt Hh).
- exact Mu.
- unfold Yik;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(YjB(YI(Seq A D)) (Some(YI A))=Some k)in W;change(Ykd0 es rest)with(1+YI A+YI D);assert(Kk:k=1+YI A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition Ykd1 d:prog 64:=let p:=Yh d in suffix_at(Nat.pred(YaWd p))p.
Definition Ykd2 d:list(exp 64):=match Ykd1 d with Seq _(Dec _ _(panLang.RStruct es)_)=>es|_=>[]end.
Definition Ykd3 d:prog 64:=match Ykd1 d with Seq _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Lemma Ykd4:Ykd1 guestFn_p256_fp_mul=Ykcz(Ykd2 guestFn_p256_fp_mul) (Ykd3 guestFn_p256_fp_mul). Proof. reflexivity. Qed.
Lemma Ykd5:Ykd1 guestFn_p256_fp_sqr=Ykcz(Ykd2 guestFn_p256_fp_sqr) (Ykd3 guestFn_p256_fp_sqr). Proof. reflexivity. Qed.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWd(Yh d))) (Yh d),YdJ c(YFS true),YdJ c(YFS false),YdJ c(Ykd3 d)with
|Some a,Some p1,Some p2,Some p3=>Some(a+(Ykd0(Ykd2 d) (Ykd3 d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Yds F c ->Ykd1 d=Ykcz(Ykd2 d) (Ykd3 d) ->carry_quote c d=Some n ->@Ycm F YI(Yh d)n.
Proof.
intros Env Sh;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(YdJ c(YFS true))as[p1|]eqn:Q1;[|discriminate];
destruct(YdJ c(YFS false))as[p2|]eqn:Q2;[|discriminate];destruct(YdJ c(Ykd3 d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
apply(@prefix_price_sound F c Env _ _ _ A);change(suffix_at(Nat.pred(YaWd(Yh d))) (Yh d))with(Ykd1 d);rewrite Sh.
exact(carry_tail_price _ _ p1 p2 p3(@Ye6 F c Env _ _ Q1) (@Ye6 F c Env _ _ Q2) (@Ye6 F c Env _ _ Q3)).
Qed.
End QdMI.

Module QwV.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhL QoW Qa5K Q7k QhI QkL QK9 QAP QdMA QdM9 QdMD QdME QdMH QdMI.

Open Scope N_scope.

 
Definition Ykd6:N:=2121713847054.
Definition Ykd7:N:=2121713846756.
Definition Ykd8(o:option N) (k:N):bool:=match o with Some n=>n=?k|None=>false end.
Lemma Ykd9:Ykd8(carry_quote(YaX YaqE)guestFn_p256_fp_mul)Ykd6=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkdA:Ykd8(carry_quote(YaX YaqE)guestFn_p256_fp_sqr)Ykd7=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkdB {F}:@Yds F(YaX YaqE).
Proof. unfold YaqE;apply QoW.YI6,Qa2m.YaWA. Qed.
Lemma YkdC F c d k:@Yds F c ->Ykd1 d=Ykcz(Ykd2 d) (Ykd3 d) ->Ykd8(carry_quote c d)k=true ->@Ycm F YI(Yh d)k.
Proof.
intros E T Q;destruct(carry_quote c d)as[n|]eqn:C;[|discriminate Q];apply N.eqb_eq in Q;subst n;exact(carry_quote_sound F c d k E T C).
Qed.
Theorem YkdD F:@Ycm F YI(Yh guestFn_p256_fp_mul)Ykd6.
Proof. exact(YkdC F _ _ _ YkdB Ykd4 Ykd9). Qed.
Theorem YkdE F:@Ycm F YI(Yh guestFn_p256_fp_sqr)Ykd7.
Proof. exact(YkdC F _ _ _ YkdB Ykd5 YkdA). Qed.
Definition fact(f:string) (n:N):mlstring*N:=(strlit f,n).
Definition YkdF:list(mlstring*N):=[
fact "keccak256" 3322741437784;
fact "frame_open" 5856480364847;
fact "u256_mod" 4380867042020;
fact "u256_mulmod" 4380867062020;
fact "u256_addmod" 4380867062020;
fact "fn_mul" 4380867062120;
fact "p256_fp_mul" 2121713847054;
fact "p256_fp_sqr" 2121713846756;
fact "pre_alt_bn128_pairing_check" 1464665194170740573;
fact "pre_alt_bn128_add" 97357413;
fact "pre_alt_bn128_mul" 237851970;
fact "pre_modexp" 2270977039220978350;
fact "pre_bls_g1_add" 325676997;
fact "pre_bls_g1_msm" 27516779231976984;
fact "pre_bls_g2_add" 326244772;
fact "pre_bls_g2_msm" 44941879462507839;
fact "pre_bls_pairing" 88251401443984480;
fact "pre_bls_map_fp_to_g1" 349605277;
fact "pre_bls_map_fp2_to_g2" 876196812;
fact "pre_kzg_point_evaluation" 2797778455].
Lemma Y9X:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Context {F:Type}.
Lemma named f p0 n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p0 ->@Ycm F YI p0 n ->@YNL F(fact f n).
Proof. intros D B ps p sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.
Lemma YkdG:@Ycm F YI(Yh guestFn_keccak256)YkTr.
Proof. rewrite<-QAP.sharp_checked;exact(YkTq F). Qed.
Local Opaque YaX Yi evaluate.
Lemma open_value:@Ycm F YI(Yh guestFn_frame_open)5856480364847.
Proof. exact(Yagx _ _ _ _ _ Y9X(f_equal snd checked_constructor_prices)). Qed.
Lemma YkdH:@YNL F(fact "keccak256" 3322741437784).
Proof. refine(named "keccak256" (Yh guestFn_keccak256)_ _ _);[vm_compute;reflexivity|exact YkdG]. Qed.
Lemma YkdI:@YNL F(fact "frame_open" 5856480364847).
Proof. refine(named "frame_open" (Yh guestFn_frame_open)_ _ _);[vm_compute;reflexivity|exact open_value]. Qed.
Lemma YkdJ:@YNL F(fact "u256_mod" 4380867042020).
Proof. refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Ykcb F)]. Qed.
Lemma YkdK:@YNL F(fact "u256_mulmod" 4380867062020).
Proof. refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Ykcd F)]. Qed.
Lemma YkdL:@YNL F(fact "u256_addmod" 4380867062020).
Proof. refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Ykce F)]. Qed.
Lemma YkdM:@YNL F(fact "fn_mul" 4380867062120).
Proof. refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Ykcg F)]. Qed.
Lemma YkdN:@YNL F(fact "p256_fp_mul" 2121713847054).
Proof. refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|exact(YkdD F)]. Qed.
Lemma YkdO:@YNL F(fact "p256_fp_sqr" 2121713846756).
Proof. refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|exact(YkdE F)]. Qed.
Lemma YkdP:@YNL F(fact "pre_alt_bn128_pairing_check" 1464665194170740573).
Proof. refine(named "pre_alt_bn128_pairing_check" (Yh guestFn_pre_alt_bn128_pairing_check)_ _ _);[vm_compute;reflexivity|exact YkcV]. Qed.
Lemma YkdQ:@YNL F(fact "pre_alt_bn128_add" 97357413).
Proof. refine(named "pre_alt_bn128_add" (Yh guestFn_pre_alt_bn128_add)_ _ _);[vm_compute;reflexivity|exact Ykbr]. Qed.
Lemma YkdR:@YNL F(fact "pre_alt_bn128_mul" 237851970).
Proof. refine(named "pre_alt_bn128_mul" (Yh guestFn_pre_alt_bn128_mul)_ _ _);[vm_compute;reflexivity|exact Ykbt]. Qed.
Lemma YkdS:@YNL F(fact "pre_modexp" 2270977039220978350).
Proof. refine(named "pre_modexp" (Yh guestFn_pre_modexp)_ _ _);[vm_compute;reflexivity|exact Ykcr]. Qed.
Lemma YkdT:@YNL F(fact "pre_bls_g1_add" 325676997).
Proof. refine(named "pre_bls_g1_add" (Yh guestFn_pre_bls_g1_add)_ _ _);[vm_compute;reflexivity|exact Ykbv]. Qed.
Lemma YkdU:@YNL F(fact "pre_bls_g1_msm" 27516779231976984).
Proof. refine(named "pre_bls_g1_msm" (Yh guestFn_pre_bls_g1_msm)_ _ _);[vm_compute;reflexivity|exact Ykbx]. Qed.
Lemma YkdV:@YNL F(fact "pre_bls_g2_add" 326244772).
Proof. refine(named "pre_bls_g2_add" (Yh guestFn_pre_bls_g2_add)_ _ _);[vm_compute;reflexivity|exact Ykbz]. Qed.
Lemma YkdW:@YNL F(fact "pre_bls_g2_msm" 44941879462507839).
Proof. refine(named "pre_bls_g2_msm" (Yh guestFn_pre_bls_g2_msm)_ _ _);[vm_compute;reflexivity|exact Ykc1]. Qed.
Lemma YkdX:@YNL F(fact "pre_bls_pairing" 88251401443984480).
Proof. refine(named "pre_bls_pairing" (Yh guestFn_pre_bls_pairing)_ _ _);[vm_compute;reflexivity|exact Ykc3]. Qed.
Lemma YkdY:@YNL F(fact "pre_bls_map_fp_to_g1" 349605277).
Proof. refine(named "pre_bls_map_fp_to_g1" (Yh guestFn_pre_bls_map_fp_to_g1)_ _ _);[vm_compute;reflexivity|exact Ykc5]. Qed.
Lemma YkdZ:@YNL F(fact "pre_bls_map_fp2_to_g2" 876196812).
Proof. refine(named "pre_bls_map_fp2_to_g2" (Yh guestFn_pre_bls_map_fp2_to_g2)_ _ _);[vm_compute;reflexivity|exact Ykc7]. Qed.
Lemma Ykda:@YNL F(fact "pre_kzg_point_evaluation" 2797778455).
Proof. refine(named "pre_kzg_point_evaluation" (Yh guestFn_pre_kzg_point_evaluation)_ _ _);[vm_compute;reflexivity|exact Ykc9]. Qed.
Lemma Ykdb:List.Forall(@YNL F)YkdF.
Proof. exact(List.Forall_cons _ YkdH(List.Forall_cons _ YkdI(List.Forall_cons _ YkdJ(List.Forall_cons _ YkdK(List.Forall_cons _ YkdL(List.Forall_cons _ YkdM(List.Forall_cons _ YkdN(List.Forall_cons _ YkdO(List.Forall_cons _ YkdP(List.Forall_cons _ YkdQ(List.Forall_cons _ YkdR(List.Forall_cons _ YkdS(List.Forall_cons _ YkdT(List.Forall_cons _ YkdU(List.Forall_cons _ YkdV(List.Forall_cons _ YkdW(List.Forall_cons _ YkdX(List.Forall_cons _ YkdY(List.Forall_cons _ YkdZ(List.Forall_cons _ Ykda(List.Forall_nil _))))))))))))))))))))). Qed.
End Facts.
End QwV.

Module QtV.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV.
Open Scope N_scope.

 
Definition sharp_plan:list order:=[
Do(Row 40 "bit_length64" [top]);Do(Row 10 "u256_bit_length" [top]);Do(Row 10 "max" [(0,256);(0,256)]);Do(Row 40 "u256_from_be" [top;(0,32)]);
Do(Row 40 "is_zero_bytes" [top;(0,32)]);Do(Sink 300 "fp_reduce");Do(Sink 300 "fp_sqr");Do(Sink 300 "fp_mul");Do(Sink 300 "fp_add");
Do(Sink 300 "fp_pow");Do(Sink 300 "fp_sqrt");Do(Sink 300 "fp_neg");Do(Sink 300 "secp256k1_decompress_r");Do(Sink 300 "mod_half");
Do(Sink 300 "mod_sub");Do(Sink 300 "modinv_bin");Do(Sink 300 "fn_inv");Do(Sink 300 "fp_sub");Do(Sink 300 "ec_double");
Do(Sink 300 "ec_add_affine");Do(Sink 300 "fp_inv");Do(Sink 300 "ec_to_affine");Do(Sink 300 "ec_mul2");Do(Sink 300 "secp256k1_recover");
Do(Sink 300 "secp256k1_address_of_point");Do(Sink 300 "secp256k1_ecrecover");Do(Sink 300 "pre_ecrecover");Do(Sink 300 "blake2_g");
Do(Sink 300 "blake2b_f");Do(Row 40 "blake2b_f" [(0,2^32-1);top;top;top;top;top]);Do(Sink 300 "pre_blake2f");Do(Sink 300 "p256_fp_reduce");
Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");
Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify");Do(Sink 300 "pre_p256verify");Do(Sink 300 "pre_sha256");
Do(Sink 300 "pre_ripemd160");Do(Sink 300 "pre_identity");Do(Sink 300 "op_addmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_exp");
Do(Sink 300 "op_exp");Do(Sink 300 "u256_from_be");Do(Sink 300 "op_keccak");Do(Sink 300 "address_to_u256");Do(Sink 300 "op_address");
Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_read_length");Do(Sink 300 "_rlp_validate_items_body");Do(Sink 300 "rlp_validate_items");
Do(Sink 300 "rlp_item_total");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");
Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "get_account");Do(Sink 300 "op_balance");
Do(Sink 300 "op_origin");Do(Sink 300 "op_caller");Do(Sink 300 "op_calldataload");Do(Sink 300 "ext_code_of");Do(Sink 300 "op_extcodesize");
Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_blockhash");Do(Sink 300 "op_coinbase");Do(Sink 300 "op_prevrandao");
Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_blobhash");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "op_blobbasefee");
Do(Sink 300 "op_mload");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "set_storage");Do(Sink 300 "op_push");Do(Row 12 "rlp_be_len" [top]);
Do(Row 12 "rlp_put_be" [top;top;(0,0)]);Do(Row 12 "rlp_put_be" [top;top;(1,1)]);Do(Row 12 "rlp_put_be" [top;top;(2,2)]);
Do(Row 12 "rlp_put_be" [top;top;(3,3)]);Do(Row 12 "rlp_put_be" [top;top;(4,4)]);Do(Row 12 "rlp_put_be" [top;top;(5,5)]);
Do(Row 12 "rlp_put_be" [top;top;(6,6)]);Do(Row 12 "rlp_put_be" [top;top;(7,7)]);Do(Row 12 "rlp_put_be" [top;top;(8,8)]);
Merge "rlp_put_be" [top;top]0 8[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8)];Do(Sink 300 "rlp_write_header");
Do(Sink 300 "rlp_encode_bytes");Do(Row 40 "rlp_encode_bytes" [top;top;(20,20)]);Do(Sink 300 "rlp_encode_word");
Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "is_account_alive");
Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "is_zero_bytes");
Do(Sink 300 "precompile_index");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "compute_create2_contract_address");
Do(Row 40 "op_push" [(0,32)]);Do(Row 20 "op_log" [(0,4)])].
Definition Ykdc:list string:=[
"keccak256";"frame_open";"u256_mod";"u256_mulmod";"u256_addmod";"fn_mul";"p256_fp_mul";"p256_fp_sqr";"pre_alt_bn128_pairing_check";"pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_modexp";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_kzg_point_evaluation";"fp_reduce";"fp_sqr";"fp_mul";"fp_add";"fp_pow";"fp_sqrt";"fp_neg";"secp256k1_decompress_r";"mod_half";"mod_sub";"modinv_bin";"fn_inv";"fp_sub";"ec_double";"ec_add_affine";"fp_inv";"ec_to_affine";"ec_mul2";"secp256k1_recover";"secp256k1_address_of_point";"secp256k1_ecrecover";"pre_ecrecover";"blake2_g";"blake2b_f";"pre_blake2f";"p256_fp_reduce";"p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_ec_double";"p256_ec_add_affine";"p256_ec_mul2";"p256_verify";"pre_p256verify";"pre_sha256";"pre_ripemd160";"pre_identity";"op_addmod";"op_mulmod";"u256_exp";"op_exp";"u256_from_be";"op_keccak";"address_to_u256";"op_address";"ws_account_leaf";"rlp_read_length";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"op_balance";"op_origin";"op_caller";"op_calldataload";"ext_code_of";"op_extcodesize";"op_extcodecopy";"op_extcodehash";"op_blockhash";"op_coinbase";"op_prevrandao";"op_selfbalance";"op_blobhash";"calculate_blob_gas_price";"op_blobbasefee";"op_mload";"ws_storage_root_of";"set_storage";"op_push";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"is_account_alive";"ws_account_has_storage";"account_has_storage";"account_deployable";"is_zero_bytes";"precompile_index";"calculate_delegation_cost";"compute_create2_contract_address"].
Definition planned:state2:=List.fold_left(Ykbk trial_text)sharp_plan(Ykaq YkdF,[]).
Definition Ykdd:list N:=Eval vm_compute in List.map(fun f=>match YaX(fst planned) (strlit f)with Some n=>n|None=>0 end)Ykdc.
Definition Ykde:list(mlstring*N):=List.combine(List.map strlit Ykdc)Ykdd.
Definition sharp_rows:list row:=Eval vm_compute in snd planned.
Definition Ykdf(m:mlstring ->option N) (a:mlstring*N):bool:=match m(fst a)with Some n=>n=?snd a|None=>false end.
Definition kept(m:mlstring ->option N) (R:list row) (P:list(mlstring*N)) (T:list row):bool:=andb(List.forallb(Ykdf m)P) (list_eqb Ykaz R T).
Lemma Ykdg:kept(YaX(fst planned)) (snd planned)Ykde sharp_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ykdh F r P T:good F r ->kept(YaX(fst r)) (snd r)P T=true ->List.Forall(@YNL F)P/\List.Forall(row_fine F)T.
Proof.
intros[Env All]K;apply andb_true_iff in K as[A B];apply(Ykb1 _ row_same)in B;subst T;split;[|exact All].
apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)A a Ia)as C;unfold Ykdf in C.
destruct(YaX(fst r) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Local Opaque sharp_plan Ykaq.
Lemma Ykdi F:good F planned.
Proof. unfold planned;apply(Ykbm F _ _ _(trial_text_ok F));split;[exact(Ykas _ Ykdb)|exact(List.Forall_nil _)]. Qed.
Theorem Ykdj F:List.Forall(@YNL F)Ykde.
Proof. exact(proj1(Ykdh F _ _ _(Ykdi F)Ykdg)). Qed.
Theorem YYo F:List.Forall(row_fine F)sharp_rows.
Proof. exact(proj2(Ykdh F _ _ _(Ykdi F)Ykdg)). Qed.
End QtV.

Module QxY.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV Qc2.
Open Scope N_scope.

 
Definition Yuj:Yox:=Ykaq Ykde.
Definition Ykdk(m:mlstring ->option N)f n:bool:=match m(strlit f)with Some k=>k=?n|None=>false end.
Lemma YOv {F}:@Yds F(YaX Yuj).
Proof. exact(Ykas _(Ykdj F)). Qed.
Lemma Ykdl {F} m f p n:@Yds F(YaX m) ->option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->Ykdk(YaX m)f n=true ->@Ycm F YI p n.
Proof.
intros E D Q;unfold Ykdk in Q;destruct(YaX m(strlit f))as[k|]eqn:L;[|discriminate Q];apply N.eqb_eq in Q;subst k.
destruct(FLOOKUP Yi(strlit f))as[[ps[b sh]]|]eqn:T;[|discriminate D];injection D as<-;exact(E _ _ _ _ _ T L).
Qed.
Definition Ykdm:N:=8762041851617.
Lemma recover_checked:Ykdk(YaX Yuj) "secp256k1_recover" Ykdm=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
End QxY.

Module QJu.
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
Import Qbc QzH Qaw QU QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY Qc2 Qat QaE Qqo Qc7 QbS Qnn QJ QQ Qbm QDS Qiu QnH QaX Qc4 QaJ Qgw QN QT Qa4 QfU Qu5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Lemma Ykdn {A} (a b:A):Some a=Some b ->a=b.
Proof. congruence. Qed.
Definition Ykdo(table:mlstring->option N) (v:N):option N:=match Ygc(n2w v:word 64)dispatcher with
|Some(c,Some p)=>YjB c(YdJ table p)
|Some(c,None)=>Some c
|None=>None end.
Definition Ykdp:list N:=Eval vm_compute in List.map N.of_nat(List.seq 0 256).
Definition listed(skip:list N)v:=List.existsb(N.eqb v)skip.
Fixpoint most_leaf table skip(vs:list N):option N:=match vs with
| []=>Some 0
|v::rest=>if listed skip v then most_leaf table skip rest else YAz N.max(Ykdo table v) (most_leaf table skip rest)end.
Definition round_quote table skip:=YAz N.max(YjB 31(YdJ table Ybv)) (YjB 139(most_leaf table skip Ykdp)).


Lemma Ykdq(b:word 8):List.In(w2n b)Ykdp.
Proof.
pose proof(w2n_lt b)as L;change(dimword 8)with 256 in L.
change Ykdp with(List.map N.of_nat(List.seq 0 256));apply List.in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply List.in_seq;lia.
Qed.
 
Definition YEe {F} (s t:state 64 F) (b:word 8)j:Prop:=exists pc,
eval s(Yba(strlit "ev")0)=Some pc/\eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
source_work YI dispatcher(Ya0(Ybm(Ya5 s)pc) (w2w b))=Some j.


 
Lemma Ykdr {F} f body(s z:state 64 F)r j:
mapped s ->FLOOKUP Yi f=Some([],(body,One)) ->evaluate(Yld f,s)=(r,z) ->r<>Some TimeOut ->
source_work YI(Yld f)s=Some j ->
exists r' u h,evaluate(body,set_locals FEMPTY(dec_clock s))=(r',u) /\r'<>Some TimeOut/\
source_work YI body(set_locals FEMPTY(dec_clock s))=Some h/\j<=4+h.
Proof.
intros M Fn E Nt W;unfold Yld in E,W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W;cbn[extra.OPT_MMAP]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E,W;cbn[evaluate_body extra.OPT_MMAP]in E,W.
rewrite(proj1 M),(Yxk _ _ Fn)in E,W.
destruct(clock s=?0)eqn:C in E,W;[injection E as<- _;contradiction|].
rewrite !fix_clock_evaluate in E,W.
destruct(evaluate(body,set_locals FEMPTY(dec_clock s)))as[r' u]eqn:B.
destruct(YaN YI body(set_locals FEMPTY(dec_clock s)))as(h&H).
exists r',u,h;split;[reflexivity|split;[intros ->;injection E as<- _;contradiction|split;[exact H|]]].
rewrite H in W.
assert(Ret:YI(panLang.Return(Const(n2w 0)):prog 64)<=2)by(vm_compute;discriminate).
destruct r' as[[| | | |v|tag ex|evt]|];try destruct(negb _);cbn beta iota in W;
first[assert(1+(1+(h+0))=j)by exact(Ykdn _ _ W);lia
|assert(1+((1+(h+0))+(YI(panLang.Return(Const(n2w 0)):prog 64)+0))=j)by exact(Ykdn _ _ W);lia].
Qed.
End QJu.

Module Qrp.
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
Import Qbc QzH Qaw QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY QaE Qqo Qc7 Qnn Qbm QDS Qiu QnH Qc4 QaJ Qgw Qa4 QfU Qu5 QbW Qat QN QT QU QQ QbS QcV QaX QJ QAQ Qvl QbK QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qc2 QB5 QsL QeM QeO Qlh.
Open Scope N_scope.

 
Definition Ykds:list mlstring:=List.map strlit[
"op_blobbasefee";"destroy_account";"modify_state_commit";"increment_nonce";"move_ether";"set_code";"create_finish";"run_precompile";"frame_prologue";"frame_start";"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_create2";"op_staticcall";"op_selfdestruct";"incorporate_child_on_success";"rollback_child_access";"op_dispatch";"finish_child";"frame_epilogue"].
Definition dispatch_name:mlstring:=strlit "op_dispatch".
Definition Ykdt:list rng:=[(0,83);(84,84);(85,85);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition Ykdu(P:list(mlstring*N))f:=List.existsb(fun a=>YgZ f(fst a))P.
Definition Yg4:=all_loops trial_text Yuj sharp_rows 40.
Definition Ykdv(P:list(mlstring*N)) (w:Yox)f:Yox:=if Ykdu P f then w else if YgZ f dispatch_name then
match split_price(known w sharp_rows)Yg4 40(strlit "op") (Yh guestFn_op_dispatch)Ykdt with Some n=>w|+ (f,n)|None=>w end
else Ykbd Yg4 sharp_rows 40 w f.
Definition YQl(P:list(mlstring*N)):Yox:=List.fold_left(fun m a=>m|+ (fst a,snd a))P Yuj.
Definition Ydo P:Yox:=List.fold_left(Ykdv P)Ykds(YQl P).
Definition round_price P:option N:=YdJ(YaX(Ydo P))YV.
Definition YbV {F} root(start:state 64 F) (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yi(fst a)=Some(ps,(p,sh)) ->Yb2 root start p(snd a).
Lemma Ykdw:covers 0 Ykdt=true. Proof. reflexivity. Qed.
Lemma Y2K:FLOOKUP Yi dispatch_name=Some([(strlit "op",One)],(Yh guestFn_op_dispatch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykdx a b:YgZ a b=true ->a=b.
Proof. intro H;destruct(YeO a b)as[E|E];[exact E|discriminate H]. Qed.
Lemma put_given {F} root(start:state 64 F)m a:YiY root start(YaX m) ->YbV root start a ->YiY root start(YaX(m|+ (fst a,snd a))).
Proof.
intros E G f ps p sh n D Q;unfold YaX in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[<-|Dif];[injection Q as<-;exact(G _ _ _ D)|exact(E _ _ _ _ _ D Q)].
Qed.
Definition insideb(a:rng)n:bool:=andb(fst a<=?n) (n<=?snd a).
Lemma Ykdy a n:insideb a n=true ->inside a n.
Proof. intro H;apply andb_true_iff in H as[A B];apply N.leb_le in A;apply N.leb_le in B;apply inside_of;split;assumption. Qed.
Local Opaque evaluate Yi source_work YaX Ykde sharp_rows Ykaq.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Ykdz:Ykba Yg4 F.
Proof. exact(all_loops_ok F _ 40 _ _(trial_text_ok F)YOv(YYo F)). Qed.
Lemma Y5d P:List.Forall(YbV root start)P ->YiY root start(YaX(YQl P)).
Proof.
unfold YQl;assert(E:YiY root start(YaX Yuj))by(intros f ps p sh n D Q;apply Yfi;exact(YOv _ _ _ _ _ D Q)).
revert E;generalize Yuj as m;induction P as[|a r IH];intros m E G;[exact E|inversion G as[|? ? Ga Gr];subst;cbn[List.fold_left]].
exact(IH _(put_given root start m a E Ga)Gr).
Qed.
Lemma Yke0 P w f:YiY root start(YaX w) ->YiY root start(YaX(Ykdv P w f)).
Proof.
intro E;unfold Ykdv;destruct(Ykdu P f);[exact E|];destruct(YgZ f dispatch_name)eqn:N0.
- apply Ykdx in N0;subst f;destruct(split_price _ _ _ _ _ _)as[n|]eqn:Q;[|exact E].
refine(Y70 root start w _ _ _ _ n E Y2K _).
exact(split_body root start Yuj Yg4 YOv Ykdz sharp_rows w 40 _ _ _ n(YYo F)E Ykdw Q).
- exact(Ykbf root start Yuj Yg4 YOv Ykdz sharp_rows 40 w f(YYo F)E).
Qed.
Theorem YLV P:List.Forall(YbV root start)P ->YiY root start(YaX(Ydo P)).
Proof.
intro G;unfold Ydo;apply(Ykbe(Ykdv P) (fun w=>YiY root start(YaX w)) (fun w f=>Yke0 P w f)).
exact(Y5d P G).
Qed.
Theorem Yke1 P n:List.Forall(YbV root start)P ->round_price P=Some n ->Yb2 root start YV n.
Proof. intros G Q;exact(YNN root start _ _(YLV P G)_ _(YSR _)Q). Qed.
 
Definition split_quote P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdp then
match YdJ(YaX(Ydo P))Ybv,split_price(known(Ydo P)sharp_rows)Yg4 40(strlit "op")dispatcher rs with
|Some f,Some m=>Some(N.max(31+f) (139+m))|_,_=>None end else None.


Definition Yke2 P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdp then
option_map(N.add 139) (split_price(known(Ydo P)sharp_rows)Yg4 40(strlit "op")dispatcher rs)else None.
 


 




End Round.
 
Definition Yke3(P:list(mlstring*N)):Prop:=covered_starts(fun _ _ s0 k=>List.Forall(YbV QG.entry_call(set_clock k s0))P).
Theorem covered_table P:Yke3 P ->covered_starts(fun _ _ s0 k=>YiY QG.entry_call(set_clock k s0) (YaX(Ydo P))).
Proof. exact(YbZ _ _(fun _ _ s0 k G=>YLV QG.entry_call(set_clock k s0)P G)). Qed.
End Qrp.

Module QdMJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa7 Qbi QcX Quy QaN Qbr QJ Qam Qa5l Qa5m Qit Qak QU QN QT QbW QQ QbS QcV Qat QaE Qc7.
Open Scope N_scope.
Definition Yke4:=Yh guestFn_set_delegation.
Definition Yke5:=panLang.Load One(increment(strlit "te") (n2w 152)).
Definition Yke6:prog 64:=Seq YP1(panLang.Return(Const(n2w 0))).
Definition Yke7:=Dec(strlit "n")One Yke5(Dec(strlit "i")One(Const(n2w 0))Yke6).
Definition Yke8:=before_mark(YaeN "n")Yke4.


Definition prefix_cap:=39813036929749800234788689338144580399483.
Example prefix_price:YdJ(YaX YauM)Yke8=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yke4 YEC YP1 evaluate source_work YaX YauM.
End QdMJ.

Module QdMK.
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
Import Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qc7 Qa5l Qa5m QdMJ QaN QcX QU Qvx.


Local Opaque YEC YP1 evaluate source_work YauM YaX.



Definition count_reads {F} root(start:state 64 F)n:=
forall site count,reached root start Yke7 site ->eval site Yke5=Some(ValWord count) ->w2n count<=n.


Definition Yke9(_:exp 64) (_:prog 64):option N:=None.
End QdMK.

Module QZ3.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY Qc2.
Open Scope N_scope.

 
Definition YkeA:list order:=[Do(Row 40 "u256_byte_length" [top]);Do(Sink 300 "u256_to_be_min");Do(Sink 300 "rlp_put_u256");Do(Sink 300 "recover_authority");Do(Sink 300 "get_code");Do(Sink 300 "get_pre_state_account");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "validate_authorization_checks");Do(Sink 300 "account_exists")].
Definition YkeB:list string:=["u256_to_be_min";"rlp_put_u256";"recover_authority";"get_code";"get_pre_state_account";"is_valid_delegation";"validate_authorization_checks";"account_exists"].
Definition signed:state2:=List.fold_left(Ykbk trial_text)YkeA(Yuj,sharp_rows).
Definition YkeC:list N:=Eval vm_compute in List.map(fun f=>match YaX(fst signed) (strlit f)with Some n=>n|None=>0 end)YkeB.
Definition YkeD:list(mlstring*N):=List.combine(List.map strlit YkeB)YkeC.
Lemma YkeE:List.forallb(Ykdf(YaX(fst signed)))YkeD=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkeA Yuj sharp_rows.
Lemma YkeF F:good F signed.
Proof. unfold signed;apply(Ykbm F _ _ _(trial_text_ok F));split;[exact YOv|exact(YYo F)]. Qed.
Theorem YkeG F:List.Forall(@YNL F)YkeD.
Proof.
pose proof(proj1(YkeF F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)YkeE a Ia)as C;unfold Ykdf in C.
destruct(YaX(fst signed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition YkeH:Yox:=List.fold_left(fun m a=>m|+ (fst a,snd a))YkeD Yuj.
Local Opaque YaX.
Theorem YkeI F:@Yds F(YaX YkeH).
Proof.
unfold YkeH;pose proof(@YOv F)as E;revert E;generalize Yuj as m;generalize(YkeG F);generalize YkeD as l.
induction l as[|a l IH];intros G m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);destruct a as[f n];exact(YIE _ _ _ E Ga).
Qed.




 
End QZ3.

Module QNI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.

Import SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QX9 QbW Qat QaE Q8K QT QtG.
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
Import Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qc7 Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh.
Import list.
Import finite_map.
Import SourceSemantics.

 
Local Opaque evaluate source_work.





Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:
Ya s(strlit "i")i ->Ya s(strlit "n")n ->
eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->
Ye5 i<Ye5 n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.

 


Definition counted_price item n:=5+2+1+4+(4+item)*N.min n(Qit.Yjo 120)+2.
Local Opaque YEC YP1 evaluate source_work YauM YaX.



Definition item_mark item n(p:prog 64):=if YaeN "n" p then Some(counted_price item n)else None.


 
Definition YkeJ(m:Yox):Yox:=List.fold_left(fun m a=>m|+ (fst a,snd a))YkeD m.
Definition YkeK P:=YkeJ(Ydo P).
Definition YkeL P:option N:=match cost(known(YkeK P)sharp_rows)Yg4 40 YEC[]with Some o=>Some(rc o)|None=>None end.
Definition YkeM P n:option N:=match YkeL P with None=>None|Some item=>region_quote(item_mark item n)Yke9(YaX(YkeK P))Yke4 end.
Local Opaque Yuj sharp_rows Yg4 Yi.
Lemma YkeN {F} root(start:state 64 F)m:YiY root start(YaX m) ->YiY root start(YaX(YkeJ m)).
Proof.
unfold YkeJ;generalize(YkeG F);generalize YkeD as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply Yfi;exact(Ga ps p sh D).
Qed.


 
End QNI.

Module QyV.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Theorem decoder_capped:YjF decoder_body capped_decoder_price.
Proof.
refine(YbZ _ _ _ Yc3);intros input ctxt s0 k(_&_&_&_&_&_&_&_&_&W).
exact(reached_decoder _ _ W).
Qed.
Theorem YkeO:YjF(Yh guestFn_mpt_from_witness)YUh.
Proof. refine(YkSn _ _ _ _ _ decoder_capped);intros start D;exact(YkaL _ start _ _ capped_from_checked D). Qed.
Definition YkeP d:=YdJ(YkaH d) (Yh guestFn_state_init).
Theorem YkeQ {F} root(start:state 64 F)d n:YkeP d=Some n ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)d ->Yb2 root start(Yh guestFn_state_init)n.
Proof. intros Q D;exact(YNN root start _ _(YkaK root start d D)_ _(YSR _)Q). Qed.
Definition capped_state_init:N:=8612008928130364018811.
Example capped_init_checked:YkeP capped_decoder_price=Some capped_state_init.
Proof. vm_compute;reflexivity. Qed.
Theorem init_capped:phase_ok Init capped_state_init.
Proof. refine(YkSn _ _ _ _ _ decoder_capped);intros start D;exact(YkeQ _ start _ _ capped_init_checked D). Qed.
End QyV.

Module QdML.
Import QarF QPW QBK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Open Scope N_scope.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai Qaa QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5.

Local Opaque Yc9g baselineSubmission YVt.
Import Qxv Qro QAC QOR QjQ Qagv.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaF QaL QJ Qaf Qaa Qbe Qcm Qa4 QbH Qcx QbC Qix QkB Qai QbI QaM QEX Qro QgC Qw6 QlB Qpj.
Open Scope N_scope.
Open Scope N_scope.
Import Qbe Qa4 QaF Qcx Qix Qap QbB Qce QaY QJ Qaa Qpj QlB QcIA QwL Qcy QeM QJm QeO QsB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMu Qa1 QgM Q5c QaaP QaaQ QaaR QX4 Qbz QaO.

Import QY Qad Qak Qc7 QpO QmG QeX QcK Qap Qa0 QaJt QaJr QsB QaAm QQB Qaaz Qcp QeP Qabk Qabj Qkk Qas Qbj Qfi Qa2z Qn8 Qac Qabl QB1 QaI Qaq Qa5 QZ Qdj Qdc QCq Qab0 QaMv QaJY QAR Qacw QdFq Qae QaH Qav QaE Qat Qlh.
Open Scope N_scope.
 
Theorem YkeR:covered_starts(fun _ _ s0 k=>Yd7T(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr YkOC)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv beta.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydz5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRi(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ).
}
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[U0 P0].
destruct(YcCp QG.entry_call start 0 1 ltac:(lia)U0 P0)as(U1&P1).
assert(Frame:forall fin child,reached QG.entry_call start Qcx.finish_body fin ->QaF.YF fin child ->Qap.YH child).
{ intros fin child At Ev;destruct(YgOk input ctxt s0 k 0 fin D Zero Records U1 P1 At(N.le_0_l _))as(actual&rec&E&_&Fr&_).
unfold QaF.YF in Ev,E;rewrite Ev in E;injection E as<-;exact Fr.
}
pose proof(YgOm input ctxt s0 k D Sites Frame(fun fin At=>YhtU input ctxt s0 k 0 fin D Records U1 P1 At(N.le_0_l _))Zero)as Rollback.
exact Rollback.
Qed.
Lemma YkeS {F}(s:state 64 F)hp r:YaP s hp r ->w2n(Yaa(memory s)(Yx r)24)<=2^27.
Proof.
intros((_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_) &_).
destruct Layout as((A1&A2&A3) &_&_&Pc&_&_&_&_&_& (_&Cell) &_).
assert(E:Yaa(memory s)(Yx r)24=pos)by(unfold Yaa,Yj in*;rewrite Cell;reflexivity).
rewrite E;change(w2n Yz)with 2965299200 in A3||(let v:=eval vm_compute in(w2n Yz)in change(w2n Yz)with v in A3).
change(2^27)with 134217728;lia.
Qed.
Definition YkeT:N:=2^48.
Definition cut_rows_price size:=match Yd7N size(2^27)with Some n=>n|None=>0 end.
Lemma YkeU:(Yd7N 20(2^27)=Some(cut_rows_price 20) /\cut_rows_price 20<=YkeT) /\
Yd7N 52(2^27)=Some(cut_rows_price 52) /\cut_rows_price 52<=YkeT.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma YkeV size a b x y:a<=b ->Yd7N size a=Some x ->Yd7N size b=Some y ->x<=y.
Proof.
intros L;unfold Yd7N;destruct(YaZy _ _)as[p|];[|intro E;discriminate E].
intros E1 E2;change(Some(15+(7+(27+p))*a)=Some x)in E1;change(Some(15+(7+(27+p))*b)=Some y)in E2.
assert(X:x=15+(7+(27+p))*a)by congruence;assert(Y:y=15+(7+(27+p))*b)by congruence;rewrite X,Y.
apply(proj1(N.add_le_mono_l _ _ _));apply N.mul_le_mono_l;exact L.
Qed.
Lemma YkeW {F}(s:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "n")saved ->
YaP s hp r ->Yau r=20 \/Yau r=52 ->Qc9.YbL s(Yh guestFn_htab_truncate)YkeT.
Proof.
intros M T N Row Size.
assert(Fit:Yau r+32<dimword 64)by(destruct Size as[-> | ->];vm_compute;reflexivity).
set(d:=w2n(Yaa(memory s)(Yx r)24)-w2n saved).
assert(L:d<=2^27)by(pose proof(YkeS s hp r Row);unfold d;lia).
destruct YkeU as((Q1&B1) &Q2&B2).
assert(Q:exists bound,Yd7N(Yau r)d=Some bound/\bound<=YkeT).
{ destruct Size as[-> | ->].
- destruct(Yd7N 20 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeV _ _ _ _ _ L X Q1);lia]|].
exfalso;unfold Yd7N in X,Q1;destruct(YaZy _ _);discriminate.
- destruct(Yd7N 52 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeV _ _ _ _ _ L X Q2);lia]|].
exfalso;unfold Yd7N in X,Q2;destruct(YaZy _ _);discriminate. }
destruct Q as(bound&Q&Le);intros x t k E Ok W.
pose proof(Yd7O s hp r saved bound M T N Row Fit Q x t k E Ok W);lia.
Qed.
Theorem YkeX {F}(start:state 64 F):mapped start ->Yd7T start ->
Yb2 QG.entry_call start(Yh guestFn_htab_truncate)YkeT.
Proof.
intros Map Rows en x t k At _ E Ok W.
destruct(YcPA start en(proj1 Map)At)as(caller&child&ti&ni&Prefix&Here&Ch&_&_&Mem&T&N).
pose proof(path_mapped _ _ _ _ Map At)as Men.
destruct(Yk15 _ _ _ _ At)as(Da&Be);destruct(Yk15 _ _ _ _ Here)as(Da1&Be1).
assert(R:exists hp r,Yx r=Yaa(memory caller)child ti/\YaP caller hp r/\(Yau r=20 \/Yau r=52)).
{ destruct Prefix as[(-> & -> &Site)|(-> & -> &s&Site&A)].
- destruct(Rows caller child Site Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
exists hp,account;auto.
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(YhE _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Site C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Site)as M.
destruct(YaN YI(YVo 168 264)s)as(j&J).
destruct(Yd7S s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd79 s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:Yaa(memory caller)child 176=Yaa(memory s)child 176)by(unfold Yaa;f_equal;exact(Write _ Outside)).
exists hp,storage;rewrite Slot;auto. }
destruct R as(hp&r&Addr&Row&Size).
refine(YkeW en hp r(Yaa(memory caller)child ni)Men _ N _ Size x t k E Ok W).
- rewrite Addr;exact T.
- exact(YhG caller en hp r Mem(eq_trans Da(eq_sym Da1))(eq_trans Be(eq_sym Be1))Row).
Qed.
Theorem YkeY:YjF(Yh guestFn_htab_truncate)YkeT.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr YkeR)).
intros input ctxt s0 k(D&Rows);unfold start_setup in D;refine(YkeX _ _ Rows).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
Qed.
End QdML.

Module QdMM.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QdLE QB5 QkJ QbS QyV QdM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 




 
End QdMM.

Module Q0a.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Local Opaque YkZG YkZ1 Y6p Ys2 Yal YhM.
 
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem YkeZ m t:Y6p m YkZG=Some t ->YjF message_body m ->YjF Yal t.
Proof.
intros Q Msg;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _(YkZZ Yc3 YfK)Msg)))).
intros input ctxt s0 k(D&Facts&Count&Message)sys r u0 j Root Ms Run Good Work.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
refine(Ybrq Yal sys m YkZG t Q _ _ sys r u0 j(reached_root _ _)Ms Run Good Work).
- intros u ru tu ju At;exact(Message u ru tu ju(Yn _ _ _ _ _ _ Root At)).
- intros u ru tu ju At Mu;exact(YkZM Yal sys(Count sys Root)u ru tu ju
(conj At(YkZ5(set_clock k s0)u 0 M B U P(Yn _ _ _ _ _ _ Root At) (N.le_0_l _)))Mu).
Qed.
Theorem Ykea p m t:Y6p m YkZG=Some t ->YjF message_body m ->YJp p ->YJp(YkZ7 p m YkZ1 t).
Proof.
intros Q Msg H;pose proof(YkZ8 Yc3)as I;unfold YkZ7.
apply YCN;[|exact(YkSv _ I)].
apply YCN;[|exact(YkSu _ _ Msg I)].
apply YCN;[|exact(YkSt _ _ Msg I)].
apply YCN;[exact H|exact(YkSr _(YkeZ m t Q Msg))].
Qed.
End Facts.
End Q0a.

Module QSw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Qju Qba Qxv QaX Quc QcV QhA QJt QaL Qvv Q0a Qfm QiJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Section Facts.
Hypothesis YfK:covered_starts YE3.
Theorem Ykeb:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall h,reached QG.entry_call start YkSm h ->mapped h ->exists n,Yft h n/\n<=YCM).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros h At _.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Late) &_).
destruct(Late(N.le_0_l _))as(_&_&_&_&Grants&_).
destruct(Yj15 input ctxt s0 k(0+1)D Grants U1 P1 h ltac:(lia)At)as(n&Pot&Max).
exists n;split;[apply Y1N;exists 1%nat;exact Pot|exact Max].
Qed.
End Facts.
Theorem Ykec:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall h,reached QG.entry_call start YkSm h ->mapped h ->exists n,Yft h n/\n<=YCM).
Proof. exact(Ykeb YfK). Qed.
 
Theorem Yked row:YjF YV row ->YjF YkSm(YkSf row YCM).
Proof. exact(YkSz Yc3 row YCM Ykec). Qed.
Theorem Ykee row m:YaX(YbqZ(YkSf row YCM))(strlit "process_message_call")=Some m ->
YjF YV row ->YjF message_body m.
Proof. intros Q R;exact(YkSw _ _ Q(Yked row R)). Qed.
 
Theorem Ykef row m t p:YaX(YbqZ(YkSf row YCM))(strlit "process_message_call")=Some m ->
Y6p m YkZG=Some t ->YjF YV row ->
YJp p ->YJp(YkZ7 p m YkZ1 t).
Proof. intros Q T R;exact(Ykea Yc3 YfK p m t T(Ykee row m Q R)). Qed.
 
Definition Ykeg:=Eval vm_compute in match YaX(YbqZ(YkSf Ybqn YCM))(strlit "process_message_call")with Some m=>m|None=>0 end.
Definition Ykeh:=Eval vm_compute in match Y6p Ykeg YkZG with Some t=>t|None=>0 end.
Lemma Ykei:YaX(YbqZ(YkSf Ybqn YCM))(strlit "process_message_call")=Some Ykeg.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykej:Y6p Ykeg YkZG=Some Ykeh.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykek:YjF message_body Ykeg.
Proof. exact(Ykee _ _ Ykei(YkT2 Yc3)). Qed.
Theorem Ykel p:YJp p ->YJp(YkZ7 p Ykeg YkZ1 Ykeh).
Proof. exact(Ykef _ _ _ p Ykei Ykej(YkT2 Yc3)). Qed.
End QSw.

Module QdMN.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QxA QyV Qzh QdLU QdLQ QsD QmH QSw.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Fixpoint listed(l:list(mlstring*N))f:=match l with[]=>None|(g,n)::r=>if bool_decide(f=g)then Some n else listed r f end.
Lemma listed_in l f n:listed l f=Some n ->List.In(f,n)l.
Proof. induction l as[|[g m]r IH];intro H;[discriminate H|];cbn[listed]in H;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst g;injection H as<-;left;reflexivity|right;exact(IH H)]. Qed.
 
Definition Ykem:list(mlstring*N):=[(strlit "trap_with",26);
(strlit "alloc",84);
(strlit "memzero",2590459777786);
(strlit "htab_new",441);
(strlit "state_fresh_tx",3705);
(strlit "memeq",1088673528180);
(strlit "htab_get",1255862677210);
(strlit "heap_mark",2);
(strlit "heap_release",5);
(strlit "rlp_item_header",1000);
(strlit "scratch_release",5);
(strlit "rlp_validate_items",24500330418307569382939775373337541213868);
(strlit "rlp_item",161745781229400);
(strlit "rlp_decode_fully",161745781229418);
(strlit "mpt_fail",5);
(strlit "rlp_list_to_slices",195961234950200);
(strlit "acct_empty",122);
(strlit "memcpy",3825909825638);
(strlit "sk_make",7651819651290);
(strlit "nodedb_lookup",1255862677235);
(strlit "te_new",2590459777878);
(strlit "msg_new",2590459777878);
(strlit "htab_item",53);
(strlit "st_le64",74);
(strlit "u256_eq",29);
(strlit "lst_new",194);
(strlit "lst_push",3825909825783);
(strlit "lst_upsert_idx",442721861594939064569);
(strlit "bal_list_remove_idx",70575579403538810898811579334524);
(strlit "u256_from_be",1199038364791120855182);
(strlit "frame_mem_release",5);
(strlit "u256_mul",707);
(strlit "acct_copy",3825909825731);
(strlit "u256_add",57);
(strlit "u256_is_zero",17);
(strlit "extract_deposit_data",3652455345724040349323);
(strlit "requests_append",3825909825777);
(strlit "u256_fits_word",15);
(strlit "u256_sub",73);
(strlit "tx_chain_id",306);
(strlit "count_tokens_in_data",368934881474191032317);
(strlit "min",9);
(strlit "calculate_total_blob_gas",7);
(strlit "u256_lt",65);
(strlit "fee_mul",1729);
(strlit "calculate_blob_gas_price",803469022129495138740445509528334983873955396630439262169003);
(strlit "u256_add_carry",59);
(strlit "is_valid_delegation",36);
(strlit "tx_has_access_list",12);
(strlit "tx_is_blob",12);
(strlit "tx_is_setcode",12);
(strlit "rlp_encode_word",350488137400481480848);
(strlit "rlp_list_header_len",128);
(strlit "udiv_small5",2308);
(strlit "max",9);
(strlit "htab_find_leaf",167189148973)].
Lemma Yken:(fun T=>List.forallb(fun x=>match YaX T(fst x)with Some n=>n=?snd x|None=>false end)Ykem)capped_prices=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ykeo:list(mlstring*N):=(strlit "keccak256",YkUv)::(strlit "rlp_write_header",380)::(strlit "htab_set",YkRI)
::(strlit "trie_lookup",trie_lookup_price)::(strlit "decode_witness_to_mpt",capped_decoder_price)::Ykem.
Definition layers:list(mlstring*N):=[(strlit "clear_account_preserving_balance",2187412622648722636570639784758199);
(strlit "compute_contract_address",350488822919677950361);
(strlit "rlp_encode_list_header",384);
(strlit "rlp_encode_bytes",3825909826051);
(strlit "set_account_balance",1093706311324933168738513697032979);
(strlit "increment_nonce",1093706311324933168738513697032984);
(strlit "check_transaction",803469022129495138740445509528334983875523372598491372787366);
(strlit "validate_transaction",1033017669216408418899);
(strlit "calculate_intrinsic_cost",1033017669216408418791);
(strlit "create_ether",1093706311324933168738513697033042);
(strlit "modify_state_commit",1093706311323789467946654542836621);
(strlit "destroy_account",1093706311323789467888845978516799);
(strlit "destroy_storage",1093706311323789467832126087725211);
(strlit "jdel",6337635180394);
(strlit "acct_is_empty",1088673528228);
(strlit "set_account",56719890791579);
(strlit "jset",56719890791569);
(strlit "incorporate_tx_into_block",24015625209980529194322092325751184662091242191251904498038283836736025);
(strlit "merge_tx_into_block",17571541114596034638715835984434530063534509034540849);
(strlit "htab_union_into",952555152518169138808732485776159);
(strlit "update_builder_from_tx",24015625209980529176750551211155150023375406206817374434503774802195170);
(strlit "remove_storage_write",70575579403538810902579167366358);
(strlit "htab_del",1255862677366);
(strlit "add_storage_write",442721967382900997932);
(strlit "idx_start_storage",10954749752361119730293);
(strlit "get_pre_tx_storage",10954749684163499461685);
(strlit "ws_get_storage",10954749630013655818664);
(strlit "ws_storage_trie",8612008981024344980589);
(strlit "ws_storage_root_of",1143700630607164150364);
(strlit "stor_lookup",2511725354439);
(strlit "add_code_change",442721914488920031966);
(strlit "add_nonce_change",719423075594563306181);
(strlit "bal_remove_change",70575579403538810900067442011756);
(strlit "add_balance_change",442721914488920031960);
(strlit "bal_ensure_account",52893980967374);
(strlit "idx_start_account",1143700754289225162560);
(strlit "get_pre_tx_account",1143700683501145116139);
(strlit "ext_code_of",1143700853268117398578);
(strlit "get_code",65234873027958);
(strlit "ws_get_code",2344536205448);
(strlit "get_account",1143700788033244370610);
(strlit "get_account_optional",1143700788033244370478);
(strlit "get_pre_state_account_optional",1143700735139263404694);
(strlit "ws_get_account_optional",1143700630607164150350);
(strlit "decode_account_from_leaf",1143699139850593075372);
(strlit "rlp_item_total",24500330418307569382939775373337541214890);
(strlit "ws_account_leaf",1490756571074873);
(strlit "record_pre_state_read",51638118288557)].
Fixpoint layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>
match FLOOKUP Yi f with Some(_,(p,_))=>match Ymv(listed(r++Ykeo))2 p with Some m=>m<=?n|None=>false end|None=>false end&&layered r end.
Lemma Ykep:layered layers=true.
Proof. vm_compute;reflexivity. Qed.
Section Table.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Ykeq f n l ps p sh:YiY root start(listed l) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->Yb2 root start p n ->YiY root start(listed((f,n)::l)).
Proof. intros E D B;refine(Yau7 root start(listed l)f ps p sh _ E D _);intros x[= <-];exact B. Qed.
Lemma YeK1:FLOOKUP Yi(strlit "htab_set")=Some(match FLOOKUP Yi(strlit "htab_set")with Some(ps,_)=>ps|None=>[]end,(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yker:FLOOKUP Yi(strlit "trie_lookup")=Some(match FLOOKUP Yi(strlit "trie_lookup")with Some(ps,_)=>ps|None=>[]end,(Yh guestFn_trie_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykes:YiY root start(listed Ykem).
Proof.
intros f ps p sh n D Q;apply listed_in in Q;pose proof(proj1(List.forallb_forall _ _)Yken _ Q)as C;cbn beta iota delta[fst snd]in C.
destruct(YaX capped_prices f)as[m|]eqn:P;[|discriminate C];apply N.eqb_eq in C;subst m;exact(Yfi root start _ _(capped_prices_sound F f ps p sh n D P)).
Qed.
Theorem Yket:Yb2 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price ->YiY root start(listed Ykeo).
Proof.
intro Decoder;unfold Ykeo.
refine(Ykeq _ _ _ _ _ _(Ykeq _ _ _ _ _ _(Ykeq _ _ _ _ _ _(Ykeq _ _ _ _ _ _(Ykeq _ _ _ _ _ _ Ykes YkaJ Decoder)Yker _)YeK1 _)YkUw _)Ya67 _).
- exact(Yfi root start _ _(trie_lookup_work F)).
- exact(Yfi root start _ _ YkRK).
- exact(Yfi root start _ _ YkUx).
- exact(Yfi root start _ _ keccak_price).
Qed.
Lemma Ykeu l:layered l=true ->YiY root start(listed Ykeo) ->YiY root start(listed(l++Ykeo)).
Proof.
intros L B;induction l as[|[f n]r IH];[exact B|].
cbn[layered]in L;apply Bool.andb_true_iff in L as[Q L];specialize(IH L).
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(Ymv _ 2 p)as[m|]eqn:W;[|discriminate Q];apply N.leb_le in Q.
refine(Ykeq f n(r++Ykeo)ps p sh IH D _).
intros s r0 t k At M E Nt K;exact(N.le_trans _ _ _(YWv root start _ 2 IH p m W s r0 t k At M E Nt K)Q).
Qed.
End Table.
Definition Ykev:=layers++Ykeo.
 
Definition YQo f:=match listed Ykev f with Some n=>Some n|None=>YatX YatT YZb f end.
Theorem covered_table:covered_starts(fun _ _ s0 k=>YiY QG.entry_call(set_clock k s0)YQo).
Proof.
refine(YbZ _ _ _ decoder_capped);intros input ctxt s0 k D f ps p sh n L Q;unfold YQo in Q.
destruct(listed Ykev f)as[m|]eqn:P;[injection Q as<-;exact(Ykeu _ _ layers Ykep(Yket _ _ D)f ps p sh m L P)|].
apply Yfi;exact(Yatc _ _ _ _ _ L Q).
Qed.
End QdMN.

Module QdMO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.

Local Opaque YFb YkZG YkZ1 Y6p Ys2 Yal YhM.
 
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
 
Theorem Ykew:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->YkZh Yal sys inner_limit).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 1 _ Yc3)(Yqv 1 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root st At Ms A.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+1)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YkZN input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YkaG input ctxt s0(k+1)0 D U1 P1 Scans(Yhw 1 sys) (Yhw 1 st)
(Yos 1 _ _ _ _ Root) (Yos 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
Theorem Ykex m t:Y6p m YFb=Some t ->YjF message_body m ->YjF Yal t.
Proof.
intros Q Msg;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _(YaA _ _(YkZZ Yc3 YfK)Ykew)Msg)))).
intros input ctxt s0 k(D&Facts& (Count&Inner) &Message)sys r u0 j Root Ms Run Good Work.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
refine(Ybrq Yal sys m YFb t Q _ _ sys r u0 j(reached_root _ _)Ms Run Good Work).
- intros u ru tu ju At;exact(Message u ru tu ju(Yn _ _ _ _ _ _ Root At)).
- intros u ru tu ju At Mu;exact(YkZw Yal sys(Count sys Root) (Inner sys Root)u ru tu ju
(conj At(YkZ5(set_clock k s0)u 0 M B U P(Yn _ _ _ _ _ _ Root At) (N.le_0_l _)))Mu).
Qed.
Theorem Ykey p m t:Y6p m YFb=Some t ->YjF message_body m ->
YJp p ->YJp(replaced p Transactions(window_rows t)).
Proof. intros Q Msg H;apply YCN;[exact H|exact(YkSr _(Ykex m t Q Msg))]. Qed.
End Facts.
End QdMO.

Module QdMP.




Import QuI Quv Qut Qur QkO Q2r Q2i Qcgb QfT QmQ Qcgc QDJ Qcgd Q8v Qcai Qjz QAJ Qee Qayw QaQ Qcge Q5S Qa4 Q6K QaR Qiv QdA QbB Qkj QcYy Qcgf QcbQ QcbP QcbF QcbG Qab QcTe Qdr QAb QY QAB QhV Qv3 Q2Y.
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
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcj QNG Q6L Qcgg Q49 QaA QcM Qpf QbR QeG Qar Qb8 QT QU QdC Qcc Qdq Qau QbG Qan QZ Qbe QaF Qaj QaM Qev QxP QCA Qca QQ QbT QaL Qa8 QcB Qcm QTt Qai Qcu Qeh Qaf QJ Qac QqU QeW Qcgh Qcgi Q5x QMh QMY QGv QlD QCh QdD Qj1 QkC QkK QcJ QcW Qcf Qb7 Qfc Qcy Qaa QN Qaq Qas QG Qba Qaz Q9Y QrN QTl QfP Qco QcGy QbO Qlr Qct Qtc Qcnj Q2j Qcom Q6X Qae QVY QchI QK1 QRV Q3c QuM Qq8 Qfy QBE Qb6 QchQ QchW QchX Qc8e QcO Qchb QchR QchU QchO Qsl QzK Qch6 QlG QmL QzO Qad Qchi Qchh QTu QCM QfJ Qg6 Qoi QMF Qt2 Qcms Qcnh Qcni Qcs7 QcoQ QcoR QcoS Qcs8 QcsC Qic QpL QgE QOw QEJ QcsD QaY Qbx QbV Qb5 QbC Qb5h QhQ QmF QiI Qchf QcsE QcsF Qcu6 Qcu5 Qcnr QcoO QNh QdDc Qcu7.
Import QGD.OpusSystemCutRun.
Import QGD.OpusSystemCutLate.
Import QGD.OpusSystemCutBind.
Import QdDg.OpusSystemCutAreaPublication.
Import QdDh.OpusSystemCutLaterReady.
Import QdDi.OpusSystemCutHistoryDriverTables.
Import QdDi.OpusSystemCutHistoryLaunchHeap.
Import QaY.
Import panLang.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qd3N Qs9 Qd0 QsX.
 
Lemma Ykez(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev(Q:word 64->N->Prop):
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q ->
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev(fun _ _=>False).
Proof.
intros(initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
exists initialX;split;[exact Cb|split;[exact Warm|split;[exact Pair|split;[exact Origin|split;[exact Index|split;[exact Workspace|]]]]]].
refine(YjQ9 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input _).
intros hp parts records zones((origin&registry&regions&G0&A0&Pr&Rg&Rw) &Ix).
split;[|exact Ix].
exists origin,registry,regions;split;[exact G0|split;[exact A0|split;[exact Pr|split]]].
- intros c k J;destruct(Rg c k J)as[E|(E&_)];[now left|right;split;[exact E|intros p0 k0[]]].
- intros ad r J;destruct(Rw ad r J)as(R1&R2&_);split;[intros c k Seg;split;[exact(proj1(R1 c k Seg))|intros p0 k0[]]|split;[exact R2|intros p0 k0[]]].
Qed.
Definition Ykf0(start sys out en:S)packet bs pl rows n bo arr:=
exists(tx log buf cell dir:word 64) (floor:N) (stop msg fence first nib:word 64) (tailfin:S) (prev:table_instance) (v:word 64),
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YdV start sys bs arr) /\
(w2n(YE bs)+52<=w2n dir) /\
(w2n dir<=w2n buf) /\
(Yaj bs tx) /\
(w2n(YE bs)+52<=w2n arr+128) /\
(w2n pl+64<=w2n bs) /\
(w2n(YE bs)+52<=w2n bo) /\
(w2n bo+72<=dimword 64) /\
(2701131776<=w2n msg) /\
(FLOOKUP(globals en)YbA=Some(ValWord buf)) /\
(FLOOKUP(globals en)YaH=Some(ValWord nib)) /\
let lo:=N.max(w2n nib+64)(w2n YG)in
(lo<=w2n bs) /\
(lo<=floor) /\
(lo<=w2n arr+128) /\
(w2n bs+80<=w2n buf) /\
(w2n buf+64<=w2n tx) /\
(aligned 3 buf) /\
(w2n bo+88<=w2n arr) /\
(w2n arr+128<=w2n buf) /\
(w2n arr+128<=floor) /\
(w2n bs<=w2n arr) /\
(w2n tx<=w2n packet) /\
(w2n packet+96<=w2n stop) /\
(YkB en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
((forall w q,YaC en w q ->Ym8 bs arr tx packet q/\YiV bs buf q)) /\
(YlK en dir) /\
(Ymi tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop) /\
(Yps en dir tx) /\
(Yrv tailfin en tx packet) /\
(YsX(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first) /\
(YaC sys v prev) /\
((forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpA tx i q)) /\
((forall h,Yo sys h ->w2n h<=w2n tx)) /\
((forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev)) /\
(Ya out(strlit "pl")pl) /\
(w2n msg+176<=w2n packet) /\
(FLOOKUP(globals sys)YbA=Some(ValWord buf)) /\
(Ybc start pl) /\
(w2n YG<=w2n pl) /\
(w2n bs<=w2n dir) /\
((forall a,YgS pl bo a ->YfM owns lo bs arr buf a)) /\
forall b,reached Ybo en YbN b ->Yl b=Yl en ->
Ye0 b bs arr/\YbY b tx/\
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev(fun _ _=>False).
End QdMP.

Module QdMQ.




Import QuI Quv Qut Qur QkO Q2r Q2i Qcgb QfT QmQ Qcgc QDJ Qcgd Q8v Qcai Qjz QAJ Qee Qayw QaQ Qcge Q5S Qa4 Q6K QaR Qiv QdA QbB Qkj QcYy Qcgf QcbQ QcbP QcbF QcbG Qab QcTe Qdr QAb QY QAB QhV Qv3 Q2Y.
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
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcj QNG Q6L Qcgg Q49 QaA QcM Qpf QbR QeG Qar Qb8 QT QU QdC Qcc Qdq Qau QbG Qan QZ Qbe QaF Qaj QaM Qev QxP QCA Qca QQ QbT QaL Qa8 QcB Qcm QTt Qai Qcu Qeh Qaf QJ Qac QqU QeW Qcgh Qcgi Q5x QMh QMY QGv QlD QCh QdD Qj1 QkC QkK QcJ QcW Qcf Qb7 Qfc Qcy Qaa QN Qaq Qas QG Qba Qaz Q9Y QrN QTl QfP Qco QcGy QbO Qlr Qct Qtc Qcnj Q2j Qcom Q6X Qae QVY QchI QK1 QRV Q3c QuM Qq8 Qfy QBE Qb6 QchQ QchW QchX Qc8e QcO Qchb QchR QchU QchO Qsl QzK Qch6 QlG QmL QzO Qad Qchi Qchh QTu QCM QfJ Qg6 Qoi QMF Qt2 Qcms Qcnh Qcni Qcs7 QcoQ QcoR QcoS Qcs8 QcsC Qic QpL QgE QOw QEJ QcsD QaY Qbx QbV Qb5 QbC Qb5h QhQ QmF QiI Qchf QcsE QcsF Qcu6 Qcu5 Qcnr QcoO QNh QdDc Qcu7.
Import QGD.OpusSystemCutRun.
Import QGD.OpusSystemCutLate.
Import QGD.OpusSystemCutBind.
Import QdDg.OpusSystemCutAreaPublication.
Import QdDh.OpusSystemCutLaterReady.
Import QdDi.OpusSystemCutHistoryDriverTables.
Import QdDi.OpusSystemCutHistoryLaunchHeap.
Import QaY.
Import panLang.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdMP QsX Qcnc.
Local Definition scratchStart:N:=2952790016.
Theorem Ykf1 input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->
reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->
Yk6(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->
YEt sys ->
Yb1 start high ->YcG sys bs ->
Yh8 sys(YcW(YhV sys)) ->
(forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->forall w q,YaC sys w q ->YiV bs key q) ->
YQF sys bs arr ->
exists out en packet,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfc en/\Ya en(strlit "out")packet/\Ykf0 start sys out en packet bs pl rows n bo arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Ywp _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaE _ _ _ _ Hist);lia).
pose proof(YC0 input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeF _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YMB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yqe input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)
as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YJh start sys bs arr Map(Qau.Yae _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycu _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjsj input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)
as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&
Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjsk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(YjsW input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Yci sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb8(YZ q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y5i head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yca x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YRI start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y7r input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0
(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(Yiww _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&
LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtS sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhcG sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)YbA=Some(ValWord buf)).
{ rewrite(YVn sys before _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgS pl bo a ->YfM region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfM;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YBG sys bs tx arr owns).
pose proof(Y3L sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YBM head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb5 20 owns q ->Yb5 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Ym5 protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbM bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjsN input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal
(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder
(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>
YGD bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead
(YGF bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal
(YGE bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0
(YGC bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D
(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))
U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y66 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)
as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Yci sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YipR tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:Yyk sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YB in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached Ybo before YbN b ->Yl b=Yl before ->
Yii1 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\
forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,YnM last hp0 oldDir registry regions oldX c0 l0 ->YU p0 k0 c0 l0) ->
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(Yiz9 sys before b last prior Yfc bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev
hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia)
(YP _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjHI sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0 oldDir prev oldPacket registry regions records zones oldX
(proj1(proj1 LiveX))PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear
(YjHJ sys before b Yfc bs pl rows n bo arr tx v prev dSys
(YP _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)
ltac:(change(Ybz(Yl b)msg);now rewrite Frame)
(proj2(Yf9 before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns
Frame(conj(proj1(YirC sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first
reservation stop(YnM last hp0 oldDir registry regions oldX) (proj1(proj1 LiveX))PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))
PacketBefore))))as remaining.
pose proof(YirD sys x tailfin before b Yfc Yca
bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YBt(YnM last hp0 oldDir registry regions oldX))protected
HP(YP _ _(proj1 Map)_ _ Root)Seen
(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At
(Yn _ _ _ _ _ _ Head(Yck head x PrefixX))))
Frame ThroughWords
ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);
exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));
pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);
intros c len Piece d k0 Part;
exact(proj2(proj2(proj2(Y8e oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))
c len(Cov c len Piece)))
ltac:(lia)ltac:(lia)Size(proj1(proj1 LiveX))OldSegment Source
(YdZ sys before b bs tx Frame(Yci sys tailfin before bs tx DriverRows Pub))
ltac:(refine(YhD tailfin b tx TxFields _);
intros spec In;pose proof(YMT spec In)as Small;
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec));
rewrite Frame;unfold Yj;
refine(proj2(proj2 Published)tx 72 _ _ _);
[left;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia])
AtArea
ltac:(intros ix KeyI ReadyI;
pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);
exact(Yj2a last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf
Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))
Limits Room remaining)as obligations.
exact(Yiqr sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0(YBt(YnM last hp0 oldDir registry regions oldX))registry regions(Yj2Y last sys prior bs arr prev hp0 oldDir oldPacket registry regions
records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YYf z0 sys bs tx h0 previous RowsZ ReadyZ Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exists out,before,reservation;refine(conj Out(conj To(conj Seen(conj Output _)))).
exists tx,log,buf,cell,dir,floor,stop,msg,fence,first,nib,tailfin,prev,v.
cbv zeta.
repeat(split;[first[assumption|lia|pose proof(w2n_lt arr);lia|change(w2n YG)with 2701132496 in*;lia|exact(Yci sys tailfin before bs tx DriverRows Pub)]|]).
intros b Site Frame.
cut(Ye0 b bs arr/\YbY b tx/\
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev(YnN z0 h0 bs peers)).
{ intros(R1&R2&R3);exact(conj R1(conj R2(Ykez _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R3))). }
{ split.
2:{ split.
- refine(YhD tailfin b tx TxFields _).
intros spec In;pose proof(YMT spec In)as Small.
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec)).
rewrite Frame;unfold Yj.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
- refine(proj2(AtBuilder b Site Frame)_ _).
intros p0 k0(q&Iq&Wq&Rq&Tq&Seg)c0 l0 Piece.
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YZR sys b bs tx arr _ _ RegistryB Arr
(YdZ sys before b bs tx Frame
(Yci sys tailfin before bs tx DriverRows Pub))). }
Qed.
End QdMQ.

Module QdMR.




Import Classical.
Import Ast HostMemory.

Import QxV Qln Qai9 QNB QF7 QmP QMB QuF Qxr Q4z QNO QSq Q0i QLm QAv Q1z Qou Q1y Q1I QFz Q2K QTy QPT QSC QLU QPt QTx QR5 QTB QUb QTz Qmo QQ9 QSi QUj QRJ QQw QOJ QTR QTK QUt QUW QUu QTF QSc QTA QtS QGR QDZ QXL QVc QQf QQD QUp QWQ QXg QXA QPe QYr Qp4 Qxd QOT QZp Q1C QFW QKD QXr QXe QVf Q1Y Qka QM2 QW3 QZS QZo Qko Q1m Q1Q QW5 QNL QYP Q1Z Q0V Q2Z QyI QEf Q2J QDu Q1f QYh QVS QFr QEP QQq QLX Q2T Q3u QWs QwQ QiD Q0j QTr QmE Q4q Q3K QMd QJ5 Q4E QMq Qxe Q06 QRD QYi QOh Qnx QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy QTn QD6 QVm QwZ QGU Q3l QWr QXh Q1T Q3t Qh4 Qhh Qgd QCo Q12 QYR QB9 QSg QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE QOV Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QLd Q3b.

Import Q5i Q5y QNH Q3i QEb Qs5 QCG Qvt Q5K Q4X Q3z QSY QQS QQg Q3I QCR QNS QTT QMD Qv7 QOD QSl QWJ QR7 Qni Qqy QLM Qn7 Q1M QTm Qjd QRk QSz QPQ QQs QGP QXs QIq QE5 QsI QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S QFM Q5a Qb4J.
Import SourceSemantics.
Import finite_map.
Import QqY Q6F Q5d QQ7 QFT Qtv QatS QVJ QVQ QVX QW2 Qawc Q6G QIw QZD Quz QHQ QSQ QvF QyP Qawa Q4i QatN Qasz QBa Qawb QarI QBI Q0Y QWv QF2 QXl Q0I Qawf Qoh Q7Q QwI Qnv Qmk Qn8 QuW Qw4 QyD QKT QNA Q9E QaB8 QyE Q23 QaBC Q4J Q2O QaB7 QaCb Q0E QxG Q2V QIX Q2F Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F QZc QY7 QaCM QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Qoe QR4 QRt QSd QvH QSe Qys QLq QPj QRX QSI QSf QTf QTb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QDq QW9 Q86 QawU Qaxa Qaxb Q7C QaEd QaE5 Qsx QLF QPL QUK QU1 QRL QarJ QR6 QUq QT2 QVq QXo QaDh QaE1 QFJ QOI Qaxc Qaxd Q1d Qaqg Qa2b QaE2 Q3f QaE3 QaER QaES Qa0L QaET Qaxe Qaxf Qaxh QaY0 QaY1 QaY2 QaCE QarS QlS Qatp Qau8 Q65 Qacn Qaqi Qaqj Q57 Qars Qasq Qau6 Qau7 Qasr Qarv Qara Qarr Qaro Qarw Qarb QaYG QZe Qhm QTv Qit QU5 QKJ Q8i Qa0a Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qa11 Qa0W QaHk QpF Q7D Q8B Q73 Q4K Q8C QaNj Qaan Qarq Qarp Q2b Qaru Qarh Qarg Qarl Qarm Qaqe Qarn QaeI QabT QRZ Q3h QUT QabZ Qabd Qaba QPF QP3 QRI QHD QsB QQB QaAr QaAz QaJS QaJb QaJZ QaJc QaJd QaJe QaJg QaAx QaJf QaAu QaJj QaJk QaJl QaJr QaZO QaJo QaJi QaZP QaZQ QaZR QaJm QaJp QaZT QaZS QaZU Qaar Qaat Qaau QaZn QaZi QaZb QaZe Qaav QaJT Qaaw Qaax Qab0 QaXF QSL QDh QIU QaXx Qah4 Qaxi Qaxj Qaxk Qaxm Qaxo Qaxl Qaxp QaNI Qann QaXV Q7I QaWv Qaxr Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QnM Qaxz Qay0 Qay1 Qay2 Qay3.
Import words alignment.
Import QBf QPP Qaxg Qcgb Qch7 Qch8 QchA Qch9 QchB QchI Qch6 Qcnh Qcni.
Import Base.
Import Qb7h Qyk QXz Qb79 Qb7Z Qb7b Qb77 Q8l Qc5V Qb5T Qb4V Qb7x QiC Qay5 Qay4 Qay6 Qb4f Qc5W Qc2v Qb7w Qava Qce2 Qb0U Qce8 QceB QceC QcpE QuY Qcp1 QcpD Qce3 QceM Q6V Qahk Qanu Qana Q5V Q5O Q6t Qabn Q7P Qac0 Q6U Q5X QWn QacT Qts Qacc QaiR Qayg QaiQ QaiN QaiO QU6 Qayf QavQ Qacd Qayh Qayi Qayj Qabq QKg Q8W Qace Q8d Qacs Qayk Qayl Qaym Qayn Qauw Q90 QYe Q6H Qayz QazF QazG QazH Qan8 QFn QazL Qly Q5r Qb0K Qb0L Q6m Q8E QaiF QaiG QaRY QaRZ Qb0N Qgs QsP QZy QZK Qzr QaF2 Q1W QVi QCW Qaal Q6k Qac1 Q8P QBO QaNU QaNV Qw5 Qabp QaNS QT1 Q41 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA QaYD Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt QQl QxE Qb0T Qac2 QD9 Qo9 QPA QaF1 QaF0 QMm Q5W Qabo QaKQ QaN5 QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH QaRF QaRc QaYB Q2Q Qabm Q0c QvE QyH QqZ QuX QDP QAq QrC QFD QCf Qy5 QDl QBG QD2 Q4U QWO QWl QJC Q3p QFL QIk QaY3 QaY4 QaY5 QNG QKQ QNQ QGJ QcSY QcSg QQd QOf QPd QCb QLA QF0 Qxj Qx1 QAI QBs Qu0 QFb QcSf QcSh Qb0Y QZ6 Qb0W QcSi Q7i QcSq Qjg QBA QjP Qks QDQ QSH Qyh QZT QvT Qjs QVa QcSr QcSs QcSt QcSz QYo QbnK Q5q QcSj Qbn8 Ql7 QpV QcT3 QcT0 QcT4 QYW QcT9 QTN QZn QNF Q4x Qmt QL1 QND Qb0V QcZs Qcah Qvd QuN Qcai Q8v Q5S QcbQ QcbP QcbO QcbF QcbG QcZv QcbT QcbS QcbN Qwv QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y Q5x Q8T Qca5 QcTV Qcba QcbX QcbY QcbZ Qcbc Qcc0 QcZI Qcc7 Q6Q Qcc2 QcZO Qcc8 QccS QccR Qccc Qccl Qcd2 QcZz Qca7 Q84 Qca3 Qcd3 Qcaf QcYr QYs QYt QcTT Qu6 QcP1 QL6 QL9 QN6 QwM Qg7 QPK QI2 Q1l QbNp Qxm QQN Q9U QbM0 Q6a QiW QZL QPD QCB Q7e Q9T Qm5 Q45 QdF Q1R QnT Q98 QzM QAU QQx Q4y QXw QbDU QbAT QbAQ QbAS Q1g QX7 QV8 Q81 QbPu QLR Q8m QYD Q79 QbAy QbAz QbB1 Q96 QbBB QR2 QbPp QbPq QbPr QbPs QbPt QNg Q6b QDx Q2u Q2I QVk QbDl QGQ QHS QNm QLg QHT QO6 Q4T QWo QBR Q9s QCm QUl QCp QbDc QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj Q2p QbPO QH5 QbPd Q7f QbPv Q2z QbPT QbPU QbPV QbPS QsH QbPw QZb QXp Q0x QWM QJJ QCk Qtm QXB Q97 QI9 QAN QI3 QQj Qxv Qqv QNs QNJ Q89 Q3r QMS QJp Qk2 QIT QFQ Qmg Qeg QLz QfG Qzn QpB Qqb QtC Qt3 Qqt QoW QO5 QVw QBo Q9Z QUy QDT QakS QQu Q7n Qb9Y Qb9W Qb9X Qb9d Q7p QBz Qmd QiG QqM Qx7 Qkl Qq7 QBN Qs3 Qup QCK QC4 QnE QCg Qqa QtD QEr QDF QCq QoQ QwC QCD QDB QDw Qfi QFS QBc QGB QG2 QGS Qxk QGT QjE Qf5 QBp QoU Qk5 QEN Qpa QEa QAh QFc QLf QHR QM7 Q39 QOU QFh Q09 Qsj QsL Qob QzQ Qwc QmV QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ QcV Q4h Q7k QUJ Qvl QbS QfU QCC Qc9 QtP Qyo QpD Q6r QaF4 QVF Q8r QjK Qt6 Qe5 Qzt Qvk MessageFields QNk QV7 QJb QJU QOG QVA QzH QEG QEL Qae0 Q0f Qx4 Q5g QGt QSN QSk QKI QIi QTL QN3 QDe QP7 QN4 Qym QJg QbPx QxX QU3 QVo QbPy Q9R Q9S QMU Q92 QRR QVC Qb3t Qb3u Qu1 QbCX QR3 Qet QwG QJa QJe QII QK3 QKy QlJ QXS Q0Q Q1a Qacr QQ8 Qzm QUf QCi QbPz QbQ0 QCs QbQ1 QbQ2 QbQ3 QbQ4 QbQ5 QbQ6 QbQ7 QUM QCZ QE0 QTj QKL QagK QaqN QaqP QadP QadO Qa9R QxW QV9 QVu QIu QpC QPs QI8 QNf QbRD QCt QbRE QBK QaK8 QEX QX0 Qk4 QQt QFo Q1G Q3j Q0P QQk Q2W QOF Q3G Q2a QYn QX3 QBu Qwr Qsg QxS QGE Qvf Qta QBW QBX QFt QGd QjQ Qye QGx QIs QzB Qxi QqN QwJ QqR QDY Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Q2f QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM QBk QuA Q8x Qma Qro QW4 QYE QAf Qqm QKE QayX QaMf QWx QTp QakF QRK Q93 QS2 Qsk Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QbrZ Q87 Qbro QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QsJ QiP Q9K Q4n QbQf QLD QLn QkP QAu QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qj8 QtZ Qu5 QVE QwN Q3H QSW Qyx Qyr QWE QQZ Qqn Qpm Qnk QgL Q6P Qsu QpW Qsz QeI Qgr Qmc QkE QWR Qjl Qfb QjA Qkb Q1p QGL QIQ QVN QMM Q3y Q6Y Q60 QnH Qx9 QQT Q1q QAt QSX QOl QWf Q7c Qbrl Q8V QVd QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qwj QF9 QFR QYB QNo QY8 QZl QA4 Qzo Q0t Qfc Qmb QNE QJ7 QyC QnP Q0e Q5p Qrq QSU QPJ QTh QTk QE7 Qf8 QEg Q15 Qaab QL8 Qn4 QO8 QZX QtT QBJ Qo0 Qabv QVW Qqr Qlt QhR QAn Q63 Qacw Q7V QUw Qcd5 Qb8W Qcd6 Qb8V QbQI Ql5 Q7R Q6z Q2g Qbfw Qbrq Qbrf Qbrg Qt7 QJB Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QfN Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QcZZ QcZe QRa Qpd QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbQ8 Q7a Q5J Qb6 QHg QcZc QcQ3 Q7b QcQR QcQU Q82 QcQ4 Q3a QRv Qkz Q4A QQO Q8s QZq Q75 QpP QEz Qoy Qb5C Q94 QOX QgM QX4 Q5c Q9J Qb5D Qb5E QbDB Q6n Q8R Q5R Qe3 Qr6 QnO QGe Qnr QIC Qpk QwR Q74 QAM QmO QiI Qb5A Q7s Q0K Q5Z Q9o QP1 QoA.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb QbQS QQF QPh QSR QDz QBj Qqg QQ5 QE9 Ql3 QiY QfO QHY QkF QcW Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV Qui QpU Que RunInvCont Qon Qum Qh2 Qtb QEO QBy QFj Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj QBb QfI QDV QCL QC5 QDs Qyp Qu9 QvJ Qvn Qva Qt1 Qsh QzJ QmW QC8 QEj Qq2 QEd QDC QgN Qxo QwF QDm QG7 QE8 QHf QsS QyZ QC3 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY Qmp QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU QFE QGF QFy Qi1 QAW QG3 QHH QHA QGC QGG Qpx QmI QzX QHW QHV QgZ Qfd Qkd QGH QES QrW QAx QBS Qs7 Qqd QDG QEZ Qsr Qsd QAa QCU Quw QBV QCr Qwk QCQ QHF QgK QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg QH9 QeS QnF Qim Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 QJE QKi QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS QmJ QkH Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qjp QKC Qv6 QlA Qvy QrM QAK QDp QDD QDE QDL QDc QDd QKF Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect QKV QKO QJv Qpn Qrs QwS Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq QoT QsT Qm4 Qlw Qqu QAE QiZ QdI QjV Qcb Qpc QrX QEy QKZ QGW QGa QAT QIz QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun Qvz QB8 QnW FirstDirectRows QvB Qmy QgD QNp QIV QMO QHy QKh QJ2 QKz QIN Qw2 QEE Qcp QLV QJG QiX QFk QGV QD0 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi QFX QK4 QFp QHU QpK QMz QOc QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qub QP5 QAZ QKv QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QbU QdQ Qi3 Qjq Qgv Qll Qa3 Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2 SiteEm QrI Qsq Qiq Qkh QkS Qmr Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qs8 QsE Qs0 QmZ CoreSites3 QaZ QqL QdZ Qsc QlW QyN QyS QoO Qoa QiA Qxu QCw QqO QgC QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe QbQU QA8 QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 QWp QIg QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdX QIf Qrb Qwb Qtn Qk3 Qck QcP Qr7 QQe QQI QhE QAR QDO QfF Qde QrV Q8g Qbh Qbq QOt QHJ Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QbQl QbQn Q29 QuU Qnm Qdn QpG Qqc QkB QQa QyA QaJs QlQ Qvg Qpe QLa QK5 QpJ Qxp QLT QmA Qph Qky QbD QLN QdU QxI QxO Qgu QEW QOa QbF Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ Qji Qdh QbL QeZ QnV Qjo Qep Qps Qy8 QLZ Qa0 QNZ QmT QIe QY6 QlH QqE Qwe Qkw QBF QaMd Qxx QbQo QN5 QWN QqA QyU QjB Qzu QHh QwW QtB QL0 Quj QLS Q0m QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qh7 Qqi Qgn Qi8 QbrF QcZ Qyn QbrG Qqp Qap Qqx QgA QbrH Q5o QJR Q0n QZr QrL QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qj4 QdG QpQ QqT Qeh Qj3 Ql9 Qiu Qb7 QmD Qd8 QkT Qp3 QlL Qgy Qjy Qq0 QjH Qjj QtI Qs2 Qua QvK Qu7 QpI Quk Qvh Qvc QtU QvM QvO QvR Qrt Qrf Qtq QsA Qtg Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt Qbm Qnt Qcz QlT Qo3 Qlc QdH Qb3 QkM Qd3 Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qme Qrn QoC Qpz QrK Qi4 Qqj Qfv Qse Qok Qb4 Qi5 Qju Qne Qmz Qkv QfV Qtd Qn2 Qnp QtJ QoF QnX QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk QqV Qff Qh9 QkA QvY QvZ QBQ Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU QcJU QcJN Qcdq Qcdi QyG Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt QcYW QbM Qpu QPH QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qlg QMf Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH BBCopy Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4 QRr QLh.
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
Import QbXE QcBo Qc2u QTM QbWY Qcd9 QIW QpN Qug QIb QcHC QZQ QLW QpR Qpp QqU QWP QcHF QcHJ QSE Q9a Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q7z QcC1 QUA Qm8 QT9 QcoG Q53 Q6R QM0 QcoH QcoI QcoJ QkG Qjw QEt Q0u QUc Qeu Q0g QLL Qu3 QZC Q0v QS1 Q0w QN1 QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QyQ Qtc Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Q2w QiH Qbf Qby Qa1 QaT QaB Qca QgB QKd QeE QGN QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu Q0N QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH QaM QaV QeD Qd6 QqK QPl Qbo Qdb Qbl Qev Qdw Qlz QaO QuB Qcc QmK Qc1 QdS QjY Qay QDi Qdc Qb1 QaH QgO QaC Qcr QhF QV5 QoG Qq4 QbQ QdE QIZ Qa9 Qol Qcl Qbs Qjb Qwh Qqe QaS Qcs Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qdv QXG Qh5 Q1H Qgm QP2 QQV Q1i QU9 QOY QQh QX8 Q3d Q3A Q34 QCv QtY Q4d Qje Qnl QkX Qre Qic QSG Qcdz QLx QZE QaL QaF Qv9 QcoN Qb1L QCA QNh QcoO Q1j QQ3 Qcos Qvs Qcom Qcu5 QcsF QcGy QdD QMY Qc5U Qcty Q6O.
Import panProps.
Import QXX QBU QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL QEv Qoi Qe9 Qhv QkI Qem QFY QOP QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI Qcj QMj QVM QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU QT4 QHB QXW QYu QSA QM9 Qbt Qb9 QaI QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f QRV Q2r Q2i QwD Qdf Qcga Qcgc QVY Q9X QK1 QcnU Qae Qcq Qab Qm1 Qb8t Qcnf Qcna Qcnc Q3c QchG QchE QchD Q9V QTu Qrx Qcng QYJ QaW QOK Qc8t Qcaj Q2Y QmL Q4b QchP Qv3 QfJ Qbi QQb QgE Qt2 QfT QAJ QDJ Q8a QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QvL QIP QaR QaA QcM Qpf Qw7 QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qaq Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QfP QsX Qco QbO QEJ Qad Qee Qd0 QFm Q9k Q43 QT8 QUz Q3m Qir Qah Qaf Qaa Qaj QQ Qbb QY Qkj QaQ Qbd Q9p QCh QeW QMh Qsl QlG QPE QWA QMF QUB QzS Qax Qcnj.

Import QAy Qcnk Q2j Qcno QcnQ Qc57 Qaw6 Qg6 Qvw QcnR QcnT Qau Qi2 Qd3N Qd3O Qd3R Qd36 QdDb QdDc Qd3Q Q6X Q9Y QWh QcuC Qkx QcpF QtL QTl Qdq Qlr Qcu7.
Import QGD.OpusSystemCutRun.
Import QGD.OpusSystemCutLate.
Import QGD.OpusSystemCutExtTarget.
Import QGD.OpusSystemCutEntry.
Import QuI Quv Qut Qur QkO Q2r Q2i Qcgb QfT QmQ Qcgc QDJ Qcgd Q8v Qcai Qjz QAJ Qee Qayw QaQ Qcge Q5S Qa4 Q6K QaR Qiv QdA QbB Qkj QcYy Qcgf QcbQ QcbP QcbF QcbG Qab QcTe Qdr QAb QY QAB QhV Qv3 Q2Y.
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
Import Qcj QNG Q6L Qcgg Q49 QaA QcM Qpf QbR QeG Qar Qb8 QT QU QdC Qcc Qdq Qau QbG Qan QZ Qbe QaF Qaj QaM Qev QxP QCA Qca QQ QbT QaL Qa8 QcB Qcm QTt Qai Qcu Qeh Qaf QJ Qac QqU QeW Qcgh Qcgi Q5x QMh QMY QGv QlD QCh QdD Qj1 QkC QkK QcJ QcW Qcf Qb7 Qfc Qcy Qaa QN Qaq Qas QG Qba Qaz Q9Y QrN QTl QfP Qco QcGy QbO Qlr Qct Qtc Qcnj Q2j Qcom Q6X Qae QVY QchI QK1 QRV Q3c QuM Qq8 Qfy QBE Qb6 QchQ QchW QchX Qc8e QcO Qchb QchR QchU QchO Qsl QzK Qch6 QlG QmL QzO Qad Qchi Qchh QTu QCM QfJ Qg6 Qoi QMF Qt2 Qcms Qcnh Qcni Qcs7 QcoQ QcoR QcoS Qcs8 QcsC Qic QpL QgE QOw QEJ QcsD QaY Qbx QbV Qb5 QbC Qb5h QhQ QmF QiI Qchf QcsE QcsF Qcu6 Qcu5 Qcnr QcoO QNh QdDc Qcu7.
Import QGD.OpusSystemCutRun.
Import QGD.OpusSystemCutLate.
Import QGD.OpusSystemCutBind.
Import QdDg.OpusSystemCutAreaPublication.
Import QdDh.OpusSystemCutLaterReady.
Import QdDi.OpusSystemCutHistoryDriverTables.
Import QdDi.OpusSystemCutHistoryLaunchHeap.
Import QaY.
Import panLang.
Import Qc2w QDR QEJ QeR Qb4f Qb7k Qaxj QzK Qbp4 Qfn.
Import QdDi.OpusSystemCutFirstScan.
Import QdDi.OpusSystemCutFirstSeed.
Import QdDi.OpusSystemCutFirstMark.
Import QGD.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdMP QsX.
Local Definition scratchStart:N:=2952790016.
Theorem Ykf2 input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->
reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->
Yk6(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->
YEt sys ->
Yb1 start high ->YcG sys bs ->
Yh8 sys(YcW(YhV sys)) ->
(forall w q,YaC sys w q ->forall c l,YZ q c l ->w2n c+l<=w2n bs) ->
Yr1 sys bs ->sourceBase<=w2n lo0 ->
(forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->initialized_builder_tables sys lo0 key YvL) ->
exists out en packet,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfc en/\Ya en(strlit "out")packet/\
Ykf0 start sys out en packet bs pl rows n bo arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->forall w q,YaC sys w q ->YiV bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Ywp _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaE _ _ _ _ Hist);lia).
pose proof(YC0 input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\
reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeF _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YMB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yqe input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)
as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YJh start sys bs arr Map(Qau.Yae _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycu _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjsj input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)
as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&
Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjsk input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(YjsW input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Yci sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb8(YZ q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y5i head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yca x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YRI start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y7r input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0
(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->
YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yav(YZ ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtS sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)YbA=Some(ValWord buf)).
{ rewrite(YVn sys before _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgS pl bo a ->YfM region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfM;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YBG sys bs tx arr owns).
pose proof(Y3L sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YBM head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb5 20 owns q ->Yb5 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Ym5 protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbM bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjsN input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal
(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder
(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>
YGD bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead
(YGF bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal
(YGE bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0
(YGC bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D
(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))
U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y66 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)
as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Yci sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YipR tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:Yyk sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YB in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(YP _ _(proj1 Map)_ _ Root)as CodeSys.
pose proof(Yci sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(Yjsp sys bs BaseBs InitBlock)as(old0&Rows0&Ready0).
destruct(YhTJ sys bs arr BaseBs InitBlock)as(Based0&tab0& (Slot0&Zero0&_)).
assert(OuterEmpty:Qc2v.YwF before bs).
{ refine(Yjsq sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as<-;exact Zero0. }
destruct(YePN sys before _ CodeSys Seen)as(NameS&NameD).
pose proof(proj2(Yak _ _(proj1 system_account_index_name)_ _ _ _ CodeSys(proj2 system_account_index_name)Seen))as NameA.
assert(DirB:FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof PacketBefore as(_&_&_&_&_&_&_&_& (_&DirB&_) &_);exact DirB. }
pose proof(Slab0 buf BufKey)as Slab.
assert(lo0=dir).
{ pose proof Slab as(_&N1&_);change(FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord lo0))in N1.
rewrite NameD,N1 in DirB;now injection DirB. }
subst lo0.
assert(ClearSlab:forall q,(forall c l,YZ q c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf) ->target_clear sys bs tx arr q).
{ intros q Span;exact(Yjss sys bs tx arr dir buf v prev q BaseBs InitBlock OldCache(LowCache v prev OldCache)
ltac:(lia)ltac:(lia)ArrDir BufEnd Span). }
assert(Builder:forall b,reached Ybo before YbN b ->
Yl b=Yl before ->
Ye0 b bs arr/\YbY b tx/\
YV2 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev(fun _ _=>False)).
{ intros b Site Frame.
pose proof(YdZ sys before b bs tx Frame Whole)as WholeB.
assert(FieldsB:YbY b tx).
{ refine(YhD tailfin b tx TxFields _).
intros spec In;pose proof(YMT spec In)as Small.
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec)).
rewrite Frame;unfold Yj.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(Yjsr sys b bs tx arr _ old0 Rows0 Ready0 WholeB Based0 ltac:(lia)Arr)|split;[exact FieldsB|]].
assert(TablesB:Y7 before bs tx msg fence first owns).
{ pose proof(PassX protected(proj1(proj1(proj1 LiveX))))as RT.
destruct Source as(_&Db&Bb&Keep&Keys).
assert(Fit96:w2n reservation+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
pose proof RT as(_&_&_&_&_&_&_&_&TL&MF&_).
refine(Yej before bs tx msg fence first owns protected
(Yh43 tailfin before bs tx msg fence first protected reservation bytes RT(or_introl Own)
ltac:(unfold bytes;lia)ltac:(lia)ltac:(lia)Room Fit96
(Keys(strlit "heap_ptr")ltac:(cbn;tauto))(Keys(strlit "bs")ltac:(cbn;tauto))(Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)
(fun p l J=>or_introl J)). }
destruct(Yf9 before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns
Frame(conj TablesB PacketBefore))as(Tb&Pb).
assert(DomB:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal memaddrs Frame)(YbD _ _ _ _ Seen)).
assert(ByteB:be b=be sys)by exact(eq_trans(f_equal be Frame)(QQb.reached_byte_order _ _ _ _ Seen)).
pose proof(f_equal(@globals 64 HostMemory.HostMemory)Frame)as GlobalsB;change(globals b=globals before)in GlobalsB.
assert(WordsB:forall q,(forall c l,YZ q c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf) ->
forall c l a,YZ q c l ->YB c l a ->memory b a=memory sys a).
{ intros q Span c l a Seg Ca;pose proof(Span c l Seg).
exact(eq_trans(f_equal(fun u=>memory u a)Frame)(ThroughWords q(ClearSlab q Span)c l Seg ltac:(lia)a Ca)). }
assert(SlabB:initialized_builder_tables b dir buf YvL).
{ apply(Yjsm sys b YvL dir buf Slab DomB).
- intros r I;rewrite GlobalsB;cbn[YvL List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];[exact NameD|exact NameA|exact NameS].
- intros q Span a Ca;exact(WordsB q Span _ _ a(or_introl(conj eq_refl eq_refl))Ca).
- intros r I;cbn[YvL List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];unfold YNT,Yky;cbn[record_key_size record_stride builder_size builder_stride];
intuition(vm_compute;congruence).
- exact LoLow. }
destruct(YeuS sys dir buf tx LoLow BufEnd Slab)as(ac&st&edge&_&Ns&_&_&_&Rs&Sa&Ss).
assert(SpanS:forall c l,YZ st c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf).
{ intros c l Seg;pose proof(Ss c l Seg)as(E1&E2).
pose proof(Sa _ _(or_introl(conj eq_refl eq_refl)))as(E3&E4).
destruct Rs as(BaseS&_&StrideS&ContentS).
destruct(Yha sys tx _ _ _ _ ContentS BaseS StrideS c l Seg)as(_&Wide&_);lia. }
pose proof Tb as(hb&_&_&_&Hb&_&_&_&TxH&FenceH&_&_&_&_&_&_&_&_&_&FitB).
pose proof(proj2(proj2(FitB _ _(or_intror(conj eq_refl eq_refl)))))as EndB.
assert(StB:YaB b hb st).
{ refine(YeOA sys b tx hb st Rs ltac:(lia)DomB ByteB _).
intros c l a Seg Ca;exact(WordsB st SpanS c l a Seg Ca). }
assert(NsB:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx st)))by(rewrite GlobalsB,NameS;exact Ns).
refine(Yjso sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev
(YP _ _(YP _ _ CodeSys _ _(reached_child _ _ _ _ _ _ Seen ltac:(rewrite system_incorporate_shape;apply seq_left_run)))_ _ Site)
Tb Pb(YAg before b dir(w2n tx)Frame(proj1 Limits))SlabB LoLow Geo BsFloor Room Size FieldsB _ _ _).
- change(Ybz(Yl b)msg);rewrite Frame;exact FinishWarm.
- exact(Yjst sys b bs pl rows n bo arr tx log buf cell dir floor reservation _ st hb Pb FieldsB WholeB(ClearSlab st SpanS)
Hb NsB StB BsFloor ltac:(lia)ArrDir BufEnd(fun c l Seg=>match SpanS c l Seg with conj A(conj _ B)=>conj A B end)).
- exact(Yf0v sys b tx hb st HP Ns Rs NsB StB). }
unfold lo in L.
assert(Path:reached(Yh guestFn_process_unchecked_system_transaction)sys Ybo before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exists out,before,reservation;refine(conj Out(conj To(conj Seen(conj Output _)))).
exists tx,log,buf,cell,dir,floor,stop,msg,fence,first,nib,tailfin,prev,v.
cbv zeta.
repeat(split;[first[assumption|lia|pose proof(w2n_lt arr);lia|change(w2n YG)with 2701132496 in*;lia]|]).
exact Builder.
Qed.
End QdMR.

Module QdMS.




Import Classical.
Import Ast HostMemory.

Import QxV Qln Qai9 QNB QF7 QmP QMB QuF Qxr Q4z QNO QSq Q0i QLm QAv Q1z Qou Q1y Q1I QFz Q2K QTy QPT QSC QLU QPt QTx QR5 QTB QUb QTz Qmo QQ9 QSi QUj QRJ QQw QOJ QTR QTK QUt QUW QUu QTF QSc QTA QtS QGR QDZ QXL QVc QQf QQD QUp QWQ QXg QXA QPe QYr Qp4 Qxd QOT QZp Q1C QFW QKD QXr QXe QVf Q1Y Qka QM2 QW3 QZS QZo Qko Q1m Q1Q QW5 QNL QYP Q1Z Q0V Q2Z QyI QEf Q2J QDu Q1f QYh QVS QFr QEP QQq QLX Q2T Q3u QWs QwQ QiD Q0j QTr QmE Q4q Q3K QMd QJ5 Q4E QMq Qxe Q06 QRD QYi QOh Qnx QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy QTn QD6 QVm QwZ QGU Q3l QWr QXh Q1T Q3t Qh4 Qhh Qgd QCo Q12 QYR QB9 QSg QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE QOV Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QLd Q3b.

Import Q5i Q5y QNH Q3i QEb Qs5 QCG Qvt Q5K Q4X Q3z QSY QQS QQg Q3I QCR QNS QTT QMD Qv7 QOD QSl QWJ QR7 Qni Qqy QLM Qn7 Q1M QTm Qjd QRk QSz QPQ QQs QGP QXs QIq QE5 QsI QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S QFM Q5a Qb4J.
Import SourceSemantics.
Import finite_map.
Import QqY Q6F Q5d QQ7 QFT Qtv QatS QVJ QVQ QVX QW2 Qawc Q6G QIw QZD Quz QHQ QSQ QvF QyP Qawa Q4i QatN Qasz QBa Qawb QarI QBI Q0Y QWv QF2 QXl Q0I Qawf Qoh Q7Q QwI Qnv Qmk Qn8 QuW Qw4 QyD QKT QNA Q9E QaB8 QyE Q23 QaBC Q4J Q2O QaB7 QaCb Q0E QxG Q2V QIX Q2F Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F QZc QY7 QaCM QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Qoe QR4 QRt QSd QvH QSe Qys QLq QPj QRX QSI QSf QTf QTb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QDq QW9 Q86 QawU Qaxa Qaxb Q7C QaEd QaE5 Qsx QLF QPL QUK QU1 QRL QarJ QR6 QUq QT2 QVq QXo QaDh QaE1 QFJ QOI Qaxc Qaxd Q1d Qaqg Qa2b QaE2 Q3f QaE3 QaER QaES Qa0L QaET Qaxe Qaxf Qaxh QaY0 QaY1 QaY2 QaCE QarS QlS Qatp Qau8 Q65 Qacn Qaqi Qaqj Q57 Qars Qasq Qau6 Qau7 Qasr Qarv Qara Qarr Qaro Qarw Qarb QaYG QZe Qhm QTv Qit QU5 QKJ Q8i Qa0a Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qa11 Qa0W QaHk QpF Q7D Q8B Q73 Q4K Q8C QaNj Qaan Qarq Qarp Q2b Qaru Qarh Qarg Qarl Qarm Qaqe Qarn QaeI QabT QRZ Q3h QUT QabZ Qabd Qaba QPF QP3 QRI QHD QsB QQB QaAr QaAz QaJS QaJb QaJZ QaJc QaJd QaJe QaJg QaAx QaJf QaAu QaJj QaJk QaJl QaJr QaZO QaJo QaJi QaZP QaZQ QaZR QaJm QaJp QaZT QaZS QaZU Qaar Qaat Qaau QaZn QaZi QaZb QaZe Qaav QaJT Qaaw Qaax Qab0 QaXF QSL QDh QIU QaXx Qah4 Qaxi Qaxj Qaxk Qaxm Qaxo Qaxl Qaxp QaNI Qann QaXV Q7I QaWv Qaxr Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QnM Qaxz Qay0 Qay1 Qay2 Qay3.
Import words alignment.
Import QBf QPP Qaxg Qcgb Qch7 Qch8 QchA Qch9 QchB QchI Qch6 Qcnh Qcni.
Import Base.
Import Qb7h Qyk QXz Qb79 Qb7Z Qb7b Qb77 Q8l Qc5V Qb5T Qb4V Qb7x QiC Qay5 Qay4 Qay6 Qb4f Qc5W Qc2v Qb7w Qava Qce2 Qb0U Qce8 QceB QceC QcpE QuY Qcp1 QcpD Qce3 QceM Q6V Qahk Qanu Qana Q5V Q5O Q6t Qabn Q7P Qac0 Q6U Q5X QWn QacT Qts Qacc QaiR Qayg QaiQ QaiN QaiO QU6 Qayf QavQ Qacd Qayh Qayi Qayj Qabq QKg Q8W Qace Q8d Qacs Qayk Qayl Qaym Qayn Qauw Q90 QYe Q6H Qayz QazF QazG QazH Qan8 QFn QazL Qly Q5r Qb0K Qb0L Q6m Q8E QaiF QaiG QaRY QaRZ Qb0N Qgs QsP QZy QZK Qzr QaF2 Q1W QVi QCW Qaal Q6k Qac1 Q8P QBO QaNU QaNV Qw5 Qabp QaNS QT1 Q41 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA QaYD Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt QQl QxE Qb0T Qac2 QD9 Qo9 QPA QaF1 QaF0 QMm Q5W Qabo QaKQ QaN5 QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH QaRF QaRc QaYB Q2Q Qabm Q0c QvE QyH QqZ QuX QDP QAq QrC QFD QCf Qy5 QDl QBG QD2 Q4U QWO QWl QJC Q3p QFL QIk QaY3 QaY4 QaY5 QNG QKQ QNQ QGJ QcSY QcSg QQd QOf QPd QCb QLA QF0 Qxj Qx1 QAI QBs Qu0 QFb QcSf QcSh Qb0Y QZ6 Qb0W QcSi Q7i QcSq Qjg QBA QjP Qks QDQ QSH Qyh QZT QvT Qjs QVa QcSr QcSs QcSt QcSz QYo QbnK Q5q QcSj Qbn8 Ql7 QpV QcT3 QcT0 QcT4 QYW QcT9 QTN QZn QNF Q4x Qmt QL1 QND Qb0V QcZs Qcah Qvd QuN Qcai Q8v Q5S QcbQ QcbP QcbO QcbF QcbG QcZv QcbT QcbS QcbN Qwv QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y Q5x Q8T Qca5 QcTV Qcba QcbX QcbY QcbZ Qcbc Qcc0 QcZI Qcc7 Q6Q Qcc2 QcZO Qcc8 QccS QccR Qccc Qccl Qcd2 QcZz Qca7 Q84 Qca3 Qcd3 Qcaf QcYr QYs QYt QcTT Qu6 QcP1 QL6 QL9 QN6 QwM Qg7 QPK QI2 Q1l QbNp Qxm QQN Q9U QbM0 Q6a QiW QZL QPD QCB Q7e Q9T Qm5 Q45 QdF Q1R QnT Q98 QzM QAU QQx Q4y QXw QbDU QbAT QbAQ QbAS Q1g QX7 QV8 Q81 QbPu QLR Q8m QYD Q79 QbAy QbAz QbB1 Q96 QbBB QR2 QbPp QbPq QbPr QbPs QbPt QNg Q6b QDx Q2u Q2I QVk QbDl QGQ QHS QNm QLg QHT QO6 Q4T QWo QBR Q9s QCm QUl QCp QbDc QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj Q2p QbPO QH5 QbPd Q7f QbPv Q2z QbPT QbPU QbPV QbPS QsH QbPw QZb QXp Q0x QWM QJJ QCk Qtm QXB Q97 QI9 QAN QI3 QQj Qxv Qqv QNs QNJ Q89 Q3r QMS QJp Qk2 QIT QFQ Qmg Qeg QLz QfG Qzn QpB Qqb QtC Qt3 Qqt QoW QO5 QVw QBo Q9Z QUy QDT QakS QQu Q7n Qb9Y Qb9W Qb9X Qb9d Q7p QBz Qmd QiG QqM Qx7 Qkl Qq7 QBN Qs3 Qup QCK QC4 QnE QCg Qqa QtD QEr QDF QCq QoQ QwC QCD QDB QDw Qfi QFS QBc QGB QG2 QGS Qxk QGT QjE Qf5 QBp QoU Qk5 QEN Qpa QEa QAh QFc QLf QHR QM7 Q39 QOU QFh Q09 Qsj QsL Qob QzQ Qwc QmV QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ QcV Q4h Q7k QUJ Qvl QbS QfU QCC Qc9 QtP Qyo QpD Q6r QaF4 QVF Q8r QjK Qt6 Qe5 Qzt Qvk MessageFields QNk QV7 QJb QJU QOG QVA QzH QEG QEL Qae0 Q0f Qx4 Q5g QGt QSN QSk QKI QIi QTL QN3 QDe QP7 QN4 Qym QJg QbPx QxX QU3 QVo QbPy Q9R Q9S QMU Q92 QRR QVC Qb3t Qb3u Qu1 QbCX QR3 Qet QwG QJa QJe QII QK3 QKy QlJ QXS Q0Q Q1a Qacr QQ8 Qzm QUf QCi QbPz QbQ0 QCs QbQ1 QbQ2 QbQ3 QbQ4 QbQ5 QbQ6 QbQ7 QUM QCZ QE0 QTj QKL QagK QaqN QaqP QadP QadO Qa9R QxW QV9 QVu QIu QpC QPs QI8 QNf QbRD QCt QbRE QBK QaK8 QEX QX0 Qk4 QQt QFo Q1G Q3j Q0P QQk Q2W QOF Q3G Q2a QYn QX3 QBu Qwr Qsg QxS QGE Qvf Qta QBW QBX QFt QGd QjQ Qye QGx QIs QzB Qxi QqN QwJ QqR QDY Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Q2f QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM QBk QuA Q8x Qma Qro QW4 QYE QAf Qqm QKE QayX QaMf QWx QTp QakF QRK Q93 QS2 Qsk Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QbrZ Q87 Qbro QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QsJ QiP Q9K Q4n QbQf QLD QLn QkP QAu QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qj8 QtZ Qu5 QVE QwN Q3H QSW Qyx Qyr QWE QQZ Qqn Qpm Qnk QgL Q6P Qsu QpW Qsz QeI Qgr Qmc QkE QWR Qjl Qfb QjA Qkb Q1p QGL QIQ QVN QMM Q3y Q6Y Q60 QnH Qx9 QQT Q1q QAt QSX QOl QWf Q7c Qbrl Q8V QVd QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qwj QF9 QFR QYB QNo QY8 QZl QA4 Qzo Q0t Qfc Qmb QNE QJ7 QyC QnP Q0e Q5p Qrq QSU QPJ QTh QTk QE7 Qf8 QEg Q15 Qaab QL8 Qn4 QO8 QZX QtT QBJ Qo0 Qabv QVW Qqr Qlt QhR QAn Q63 Qacw Q7V QUw Qcd5 Qb8W Qcd6 Qb8V QbQI Ql5 Q7R Q6z Q2g Qbfw Qbrq Qbrf Qbrg Qt7 QJB Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QfN Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QcZZ QcZe QRa Qpd QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbQ8 Q7a Q5J Qb6 QHg QcZc QcQ3 Q7b QcQR QcQU Q82 QcQ4 Q3a QRv Qkz Q4A QQO Q8s QZq Q75 QpP QEz Qoy Qb5C Q94 QOX QgM QX4 Q5c Q9J Qb5D Qb5E QbDB Q6n Q8R Q5R Qe3 Qr6 QnO QGe Qnr QIC Qpk QwR Q74 QAM QmO QiI Qb5A Q7s Q0K Q5Z Q9o QP1 QoA.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb QbQS QQF QPh QSR QDz QBj Qqg QQ5 QE9 Ql3 QiY QfO QHY QkF QcW Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV Qui QpU Que RunInvCont Qon Qum Qh2 Qtb QEO QBy QFj Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj QBb QfI QDV QCL QC5 QDs Qyp Qu9 QvJ Qvn Qva Qt1 Qsh QzJ QmW QC8 QEj Qq2 QEd QDC QgN Qxo QwF QDm QG7 QE8 QHf QsS QyZ QC3 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY Qmp QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU QFE QGF QFy Qi1 QAW QG3 QHH QHA QGC QGG Qpx QmI QzX QHW QHV QgZ Qfd Qkd QGH QES QrW QAx QBS Qs7 Qqd QDG QEZ Qsr Qsd QAa QCU Quw QBV QCr Qwk QCQ QHF QgK QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg QH9 QeS QnF Qim Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 QJE QKi QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS QmJ QkH Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qjp QKC Qv6 QlA Qvy QrM QAK QDp QDD QDE QDL QDc QDd QKF Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect QKV QKO QJv Qpn Qrs QwS Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq QoT QsT Qm4 Qlw Qqu QAE QiZ QdI QjV Qcb Qpc QrX QEy QKZ QGW QGa QAT QIz QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun Qvz QB8 QnW FirstDirectRows QvB Qmy QgD QNp QIV QMO QHy QKh QJ2 QKz QIN Qw2 QEE Qcp QLV QJG QiX QFk QGV QD0 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi QFX QK4 QFp QHU QpK QMz QOc QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qub QP5 QAZ QKv QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QbU QdQ Qi3 Qjq Qgv Qll Qa3 Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2 SiteEm QrI Qsq Qiq Qkh QkS Qmr Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qs8 QsE Qs0 QmZ CoreSites3 QaZ QqL QdZ Qsc QlW QyN QyS QoO Qoa QiA Qxu QCw QqO QgC QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe QbQU QA8 QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 QWp QIg QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdX QIf Qrb Qwb Qtn Qk3 Qck QcP Qr7 QQe QQI QhE QAR QDO QfF Qde QrV Q8g Qbh Qbq QOt QHJ Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QbQl QbQn Q29 QuU Qnm Qdn QpG Qqc QkB QQa QyA QaJs QlQ Qvg Qpe QLa QK5 QpJ Qxp QLT QmA Qph Qky QbD QLN QdU QxI QxO Qgu QEW QOa QbF Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ Qji Qdh QbL QeZ QnV Qjo Qep Qps Qy8 QLZ Qa0 QNZ QmT QIe QY6 QlH QqE Qwe Qkw QBF QaMd Qxx QbQo QN5 QWN QqA QyU QjB Qzu QHh QwW QtB QL0 Quj QLS Q0m QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qh7 Qqi Qgn Qi8 QbrF QcZ Qyn QbrG Qqp Qap Qqx QgA QbrH Q5o QJR Q0n QZr QrL QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qj4 QdG QpQ QqT Qeh Qj3 Ql9 Qiu Qb7 QmD Qd8 QkT Qp3 QlL Qgy Qjy Qq0 QjH Qjj QtI Qs2 Qua QvK Qu7 QpI Quk Qvh Qvc QtU QvM QvO QvR Qrt Qrf Qtq QsA Qtg Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt Qbm Qnt Qcz QlT Qo3 Qlc QdH Qb3 QkM Qd3 Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qme Qrn QoC Qpz QrK Qi4 Qqj Qfv Qse Qok Qb4 Qi5 Qju Qne Qmz Qkv QfV Qtd Qn2 Qnp QtJ QoF QnX QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk QqV Qff Qh9 QkA QvY QvZ QBQ Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU QcJU QcJN Qcdq Qcdi QyG Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt QcYW QbM Qpu QPH QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qlg QMf Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH BBCopy Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4 QRr QLh.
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
Import QbXE QcBo Qc2u QTM QbWY Qcd9 QIW QpN Qug QIb QcHC QZQ QLW QpR Qpp QqU QWP QcHF QcHJ QSE Q9a Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q7z QcC1 QUA Qm8 QT9 QcoG Q53 Q6R QM0 QcoH QcoI QcoJ QkG Qjw QEt Q0u QUc Qeu Q0g QLL Qu3 QZC Q0v QS1 Q0w QN1 QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QyQ Qtc Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Q2w QiH Qbf Qby Qa1 QaT QaB Qca QgB QKd QeE QGN QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu Q0N QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH QaM QaV QeD Qd6 QqK QPl Qbo Qdb Qbl Qev Qdw Qlz QaO QuB Qcc QmK Qc1 QdS QjY Qay QDi Qdc Qb1 QaH QgO QaC Qcr QhF QV5 QoG Qq4 QbQ QdE QIZ Qa9 Qol Qcl Qbs Qjb Qwh Qqe QaS Qcs Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qdv QXG Qh5 Q1H Qgm QP2 QQV Q1i QU9 QOY QQh QX8 Q3d Q3A Q34 QCv QtY Q4d Qje Qnl QkX Qre Qic QSG Qcdz QLx QZE QaL QaF Qv9 QcoN Qb1L QCA QNh QcoO Q1j QQ3 Qcos Qvs Qcom Qcu5 QcsF QcGy QdD QMY Qc5U Qcty Q6O.
Import panProps.
Import QXX QBU QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL QEv Qoi Qe9 Qhv QkI Qem QFY QOP QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI Qcj QMj QVM QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU QT4 QHB QXW QYu QSA QM9 Qbt Qb9 QaI QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f QRV Q2r Q2i QwD Qdf Qcga Qcgc QVY Q9X QK1 QcnU Qae Qcq Qab Qm1 Qb8t Qcnf Qcna Qcnc Q3c QchG QchE QchD Q9V QTu Qrx Qcng QYJ QaW QOK Qc8t Qcaj Q2Y QmL Q4b QchP Qv3 QfJ Qbi QQb QgE Qt2 QfT QAJ QDJ Q8a QbA QOA QOw Qdr QZ QXi Q9j QBg Q9i QR8 QDA Qa5 QvL QIP QaR QaA QcM Qpf Qw7 QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qaq Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QfP QsX Qco QbO QEJ Qad Qee Qd0 QFm Q9k Q43 QT8 QUz Q3m Qir Qah Qaf Qaa Qaj QQ Qbb QY Qkj QaQ Qbd Q9p QCh QeW QMh Qsl QlG QPE QWA QMF QUB QzS Qax Qcnj.

Import QAy Qcnk Q2j Qcno QcnQ Qc57 Qaw6 Qg6 Qvw QcnR QcnT Qau Qi2 Qd3N Qd3O Qd3R Qd36 QdDb QdDc Qd3Q Q6X Q9Y QWh QcuC Qkx QcpF QtL QTl Qdq Qlr Qcu7.
Import QGD.OpusSystemCutRun.
Import QGD.OpusSystemCutLate.
Import QGD.OpusSystemCutExtTarget.
Import QGD.OpusSystemCutEntry.
Import QuI Quv Qut Qur QkO Q2r Q2i Qcgb QfT QmQ Qcgc QDJ Qcgd Q8v Qcai Qjz QAJ Qee Qayw QaQ Qcge Q5S Qa4 Q6K QaR Qiv QdA QbB Qkj QcYy Qcgf QcbQ QcbP QcbF QcbG Qab QcTe Qdr QAb QY QAB QhV Qv3 Q2Y.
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
Import Qcj QNG Q6L Qcgg Q49 QaA QcM Qpf QbR QeG Qar Qb8 QT QU QdC Qcc Qdq Qau QbG Qan QZ Qbe QaF Qaj QaM Qev QxP QCA Qca QQ QbT QaL Qa8 QcB Qcm QTt Qai Qcu Qeh Qaf QJ Qac QqU QeW Qcgh Qcgi Q5x QMh QMY QGv QlD QCh QdD Qj1 QkC QkK QcJ QcW Qcf Qb7 Qfc Qcy Qaa QN Qaq Qas QG Qba Qaz Q9Y QrN QTl QfP Qco QcGy QbO Qlr Qct Qtc Qcnj Q2j Qcom Q6X Qae QVY QchI QK1 QRV Q3c QuM Qq8 Qfy QBE Qb6 QchQ QchW QchX Qc8e QcO Qchb QchR QchU QchO Qsl QzK Qch6 QlG QmL QzO Qad Qchi Qchh QTu QCM QfJ Qg6 Qoi QMF Qt2 Qcms Qcnh Qcni Qcs7 QcoQ QcoR QcoS Qcs8 QcsC Qic QpL QgE QOw QEJ QcsD QaY Qbx QbV Qb5 QbC Qb5h QhQ QmF QiI Qchf QcsE QcsF Qcu6 Qcu5 Qcnr QcoO QNh QdDc Qcu7.
Import QGD.OpusSystemCutRun.
Import QGD.OpusSystemCutLate.
Import QGD.OpusSystemCutBind.
Import QdDg.OpusSystemCutAreaPublication.
Import QdDh.OpusSystemCutLaterReady.
Import QdDi.OpusSystemCutHistoryDriverTables.
Import QdDi.OpusSystemCutHistoryLaunchHeap.
Import QaY.
Import panLang.
Import Qc2w QDR QEJ QeR Qb4f Qb7k Qaxj QzK Qbp4 Qfn.
Import QdDi.OpusSystemCutFirstScan.
Import QdDi.OpusSystemCutFirstSeed.
Import QdDi.OpusSystemCutFirstMark.
Import QGD.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdMP QdMQ QdMR.
 
Lemma Ykf3 input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yb1 start(lower+1) ->Yf4 start(lower+1+1) ->lower+1+1<=clock inc ->YjqC start inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfc inc/\Ykf0 start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&sys&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(YaE _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Yk6 body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjqA sys inc _(proj1 Ms)Late).
destruct(Yjq9 input ctxt s0 k(lower+1)D U2 P2(YzK input ctxt s0 k(lower+1)D U P Seeds)Txs
sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(YfG start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaV b body sys).
{ destruct Target as(target&Target);destruct(Ydb6 input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YfG start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YJh start sys bs arr M(Yae _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YEt sys)
by exact(Yj5G input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Ykf1 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)
as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YF3 sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma Ykf4 input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yb1 start(lower+1) ->lower+1+1<=clock inc ->YjqD start inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfc inc/\Ykf0 start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Time(b&sys&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yl sys=Yl b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:Yk6 body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhov input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)
as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcc.YyP b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdV start sys bs arr).
{ change(YdV start(Yl sys)bs arr);rewrite Fr.
exact(YiO6 input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(Yeew input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YfG start b b2(proj1 M)Rb B2)as<-.
pose proof(Yak _ _(proj1 Qc8.block_pointer_after_init)YaV b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YfG start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj1Y input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YEt sys).
{ apply(Yhrg input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YfG start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,YaC sys w q ->forall c l,YZ q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(YfG start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(YaC(Yl sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaB b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Ya7 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yj b ws 32=Word(Yx q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:Yr1 sys bs).
{ destruct(YczA input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(YfG start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(Yr1(Yl sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yf17 input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(YfG start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->initialized_builder_tables sys lo key YvL).
{ intros key K;change(FLOOKUP(globals(Yl sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yl sys)lo buf YvL);rewrite Fr,<-F1;exact Slab. }
destruct(Ykf2 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YF3 sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen Scan))).
Qed.
Theorem Ykf5 input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yb1 start(lower+1) ->Yf4 start(lower+1+1) ->
reached QG.entry_call start Yfc inc ->lower+1+1<=clock inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfc inc/\Ykf0 start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs At Time.
destruct(YjqG input ctxt s0 k(lower+1)inc D U P At ltac:(lia))as[First|Later].
- exact(Ykf4 input ctxt s0 k lower inc D U P Seeds Time First).
- exact(Ykf3 input ctxt s0 k lower inc D U P Seeds Txs Time Later).
Qed.
End QdMS.

Module QdMT.
Import QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 QYJ QcnP QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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









Import QXX.






Import Qir Qah QBU.











Import QWA QZf Qkp QOn QVK QWZ Qd7 Qty QeH QcL.






Import QEv QbA Qdf Qe9 Qhv QkI Qem QwD Qrx QFY.







Import QbV QsF Qd5 QcB Qcd Qq8 Qfy QQU QQR QuM QBE QsX QYS QPE Qpv Qxs QM3 QnJ QzO QcM QpL Qww Qj5 QdV Qpq QOS QCX QrJ QBv QW6 QVZ QAb Qs9 QBh Qjz QFm Qx5 QbR QO3 Qbz QWq Qee QYH QYI Qy6 QzK Qa5 QEJ Qcj.

Import QMF QUB QVM QH7 QWT QmQ QXK QWe QS3 QTg QWy QUn QVU.

Import QaA Qpf QT4 QHB QeG Qar QXW QA0 QhV QbG Qan QI1 Qg6 QfH QxP QCn Qy4 Qa8 QmF Qai QGv QAB QYu QHo QaR QG Qaz Qvo QvW QtW QxF Qd0 QSA QMg QM9 Qbd Qbt Qb9 Qas QaQ QaI QU Qad QVV QZO Qbj Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QdE QN QT Qaf QJ Qbu QbX QaO QaT Qqu Qco QbO Qay Qap Qaa Qac QdT Qdb QzS QeW QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 QOn Qrx QVK QWZ Qd7 Qem QcL.

Import QEv QbA QwD Qe9 QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q8n QdE QW7 Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa Qac Qb30 QiC Qyk QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QzS QeW QUk QPR QcpI Qd36 Qd3P Qcan QMg QZO QM3 QL4 QaR Qd3Q.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QvW QtW QxF QnM QhV QdM1 Qm1 Qcnj QdMP Qco.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
 
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Ybo en ->
reached Ybo en YbN b ->Yl b=Yl en ->
reached YbN b(While outer_guard YdC)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard YdC,first_head)=(None,z) ->lower<=clock z ->
reached YbN b Yb3 z ->Ykf0 start sys out en packet bs pl rows n bo arr ->
exists tx msg fence first h0 outer sources,Yix z tx h0 outer sources/\
(exists owns,Y7 z bs tx msg fence first owns) /\
forall inner,reached Yb3 z YgL inner ->lower<=clock inner ->
(exists X,Yic inner h0 sources X) /\YkE z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site
(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&
Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya9 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:Yby b msg).
{ pose proof(YAg en b dir(w2n tx)Frame(proj1 Limits))
as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH8 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Yre b _ r p k R Piece);lia. }
pose proof(Yei b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdQ b dir(Yqk Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YEk b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YigQ item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Yixg sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q
(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdMT.

Module QdMU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq QdM3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ykf6(p:prog 64):bool:=YIV p.




Example sys_scan_merge_cut:
forallb(cut_entry Ykf6 scan_mark Yxf)(functions guestAst)=true/\
Ye7 Ykf6 scan_mark Yxf sys_body=true/\
Ye7 Ykf6 scan_mark Yxf YgL=false/\
YeZ Ykf6 sys_body=[Yfc;Yfc].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_scan_tail:exists q,Yfc=Seq Ybo q/\excludes_site scan_mark Yxf q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque YgL Ys2 YdC excludes_site Yfc.
Local Ltac Yh0 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZR _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.


Local Ltac YZ2 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZR _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykf7 {F}(sys st:state 64 F):
code sys=Yi ->reached sys_body sys YgL st ->
exists inc b first z,reached sys_body sys Yfc inc/\reached Ybo inc YbN b/\
Yl b=Yl inc/\reached YbN b(While outer_guard YdC)first/\Yl first=Yl b/\
evaluate(While outer_guard YdC,first)=(None,z) /\reached YbN b Yb3 z/\reached Yb3 z YgL st.
Proof.
intros C R;destruct sys_scan_merge_cut as(Closed&Root&Bad&Only);destruct scan_site_marks as(_&N1&N2).
destruct(Yfm _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc5 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yfc)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YP _ _ C _ _ Seen)as Ci.
destruct sys_scan_tail as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaB t0 st q0(none_code _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YgL=Ybo)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybo inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybo inc YbN b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaB t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YUu _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YgL=YbN)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbN b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
YZ2 In4 Enter2. YZ2 In4 Enter2. YZ2 In4 Enter2. YZ2 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkaB _ _ _ Cf scan_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdMU.

Module QdMV.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdD Qkx Qai Qcf Qco QbO QFx Q9D QdMP QdMS QdMT QdMU.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
 


Theorem Ykf8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yb1 start(lower+1) ->Yf4 start(lower+1+1) ->
forall sys0 st,reached QG.entry_call start body sys0 ->reached body sys0 YgL st ->lower+1+1<=clock st ->
Ye7n st(strlit "inner")inner_limit.
Proof.
intros D start U P Seeds Txs sys0 st Root0 At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(Ykf7 sys0 st(YP _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z&Route&Build&Frame&Visit&Entry&Loop&Tail&Scan).
assert(Tz:lower+1+1<=clock z)by(pose proof(YaE _ _ _ _ Scan);lia).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3.
destruct(Ykf5 input ctxt s0 k lower inc D U P Seeds Txs(Yn _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached body sys Ybo inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
assert(Tail0:reached YbN b Yb3 z)by(exact Tail).
destruct(system_directory input ctxt s0 k sys out inc b fh z packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail0 Facts)
as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Tail0))))as Rz.
destruct(All st Scan ltac:(lia))as((X&Rows) &Snap).
exact(YkaF start z st bs tx msg fence first owns h0 outer sources X M(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rz Scan))Rz Scan Tabs Dir Rows Snap).
Qed.
End QdMV.

Module QdMW.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.








End Facts.
End QdMW.

Module QdMX.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QxA QyV Qzh QdLU QdLQ QsD QmH QSw.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QdMN.
 
Definition Ykf9 f n g:=if bool_decide(g=f)then Some n else YQo g.
Definition YkfA m:=Ykf9(strlit "process_message_call")m.
Definition YkfB m:=Ymv(YkfA m)2(Yh guestFn_process_unchecked_system_transaction).
Definition checked_quote s:=Ymv(Ykf9(strlit "process_unchecked_system_transaction")s)2(Yh guestFn_process_checked_system_transaction).
Definition YkfC c:=Ymv(Ykf9(strlit "process_checked_system_transaction")c)2(Yh guestFn_process_general_purpose_requests).
Definition YkfD m:=Yas0(YkfA m)2 Yal.
Definition YkfE:=Ymv(YQo)2(Yh guestFn_process_withdrawals).
Definition params_of f:=match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end.
Lemma message_decl:FLOOKUP Yi(strlit "process_message_call")=Some(params_of(strlit "process_message_call"),(message_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkfF:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some(params_of(strlit "process_unchecked_system_transaction"),(Yh guestFn_process_unchecked_system_transaction,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkfG:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some(params_of(strlit "process_checked_system_transaction"),(Yh guestFn_process_checked_system_transaction,One)).
Proof. vm_compute;reflexivity. Qed.
Section Callers.
Local Opaque Ymv Yas0 YQo Yal.
Lemma put_call {F} root(start:state 64 F)f ps p sh n:YiY root start(YQo) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->Yb2 root start p n ->
YiY root start(Ykf9 f n).
Proof. intros E D B;refine(Yau7 root start(YQo)f ps p sh _ E D _);intros x[= <-];exact B. Qed.
Theorem YkfH m n:YjF message_body m ->YkfB m=Some n ->phase_ok SystemCall n.
Proof.
intros M Q;refine(YbZ _ _ _(YaA _ _ covered_table M));intros input ctxt s0 k[E B].
exact(YWv _ _ _ 2(put_call _ _ _ _ _ _ m E message_decl B)_ _ Q).
Qed.
Theorem YkfI s c n:phase_ok SystemCall s ->checked_quote s=Some c ->YkfC c=Some n ->phase_ok Requests n.
Proof.
intros S C Q;refine(YbZ _ _ _(YaA _ _ covered_table S));intros input ctxt s0 k[E B].
pose proof(YWv _ _ _ 2(put_call _ _ _ _ _ _ s E YkfF B)_ _ C)as Checked.
exact(YWv _ _ _ 2(put_call _ _ _ _ _ _ c E YkfG Checked)_ _ Q).
Qed.
Theorem YkfJ m n:YjF message_body m ->YkfD m=Some n ->phase_ok Transactions(window_rows n).
Proof.
intros M Q;apply YkSr;refine(YbZ _ _ _(YaA _ _ covered_table M));intros input ctxt s0 k[E B].
exact(Yas3 _ _ _ 2(put_call _ _ _ _ _ _ m E message_decl B)_ _ Q).
Qed.
Theorem YkfK n:YkfE=Some n ->phase_ok Withdrawals n.
Proof.
intro Q;refine(YbZ _ _ _ covered_table);intros input ctxt s0 k E.
exact(YWv _ _ _ 2 E _ _ Q).
Qed.
End Callers.
 
Record message_phases(m:N):={system_value:N;YkfL:N;requests_value:N;transaction_value:N;
system_is:YkfB m=Some system_value;checked_is:checked_quote system_value=Some YkfL;
requests_is:YkfC YkfL=Some requests_value;transaction_is:YkfD m=Some transaction_value}.
Definition YkfM:N:=24015625209980529214497412742563129449175827738485726998386733137494583.
Lemma YkfN:YkfE=Some YkfM.
Proof. vm_compute;reflexivity. Qed.
Theorem YkfO m(v:message_phases m)p:YjF message_body m ->YJp p ->
YJp(replaced(replaced(replaced(replaced p Withdrawals YkfM)SystemCall(system_value m v))Requests(requests_value m v))Transactions(window_rows(transaction_value m v))).
Proof.
intros M H;pose proof(YkfH m _ M(system_is m v))as S.
repeat apply YCN;[exact H|exact(YkfK _ YkfN)|exact S|exact(YkfI _ _ _ S(checked_is m v)(requests_is m v))|exact(YkfJ m _ M(transaction_is m v))].
Qed.
Definition YkfP:N:=3584127437694600571362328481884350550381466684440897635980972322822013439564.
Definition rounds_checked:N:=Eval vm_compute in match checked_quote YkfP with Some n=>n|None=>0 end.
Definition YkfQ:N:=14336509750778403528315466086350910273118655598771872499537831484679062586762.
Definition YkfR:N:=3584127807734502529026244828249905792543330331787951112586234583404845721946.
Definition YkfS:message_phases Ykeg.
Proof. refine(Build_message_phases _ YkfP rounds_checked YkfQ YkfR _ _ _ _);vm_compute;reflexivity. Defined.
Theorem YkfT p:YJp p ->
YJp(replaced(replaced(replaced(replaced p Withdrawals YkfM)SystemCall YkfP)Requests YkfQ)Transactions(window_rows YkfR)).
Proof. exact(YkfO _ YkfS p Ykek). Qed.
End QdMX.

Module QdMY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ Qat QaE Qc7 QbS QbW Qnn QbK QcV QkJ QBB Qa5h Qav Qa5c Qa5Z Qa5f Q5z Qa5i QGl QWk Q4R QWW QjN QaN QU QaZ QaH Qa5b Qa5g QnM Qvx QhV QGz QI5 QJ Qaa QuO QGj.
Open Scope N_scope.
Import QdMN QsD QdLs QGZ QdLt QdMX QEM.
Local Opaque Yi evaluate.

Import finite_map.
Import QpD Qas8 QGZ Q7B QdLs.
Open Scope N_scope.
Local Opaque Yi evaluate.
 
Definition YkfU:=Eval vm_compute in match YQo(strlit "merge_tx_into_block")with Some n=>n|None=>0 end.


Definition YkfV:=Eval vm_compute in match Ymv YQo 0 Yi5 with Some n=>n|None=>0 end.


Definition YkfW:=Eval vm_compute in Ye7m YkfV inner_limit.


Definition YkfX(n:N) (p:prog 64):option N:=match p with Dec key _ _ _=>if decide(key=strlit "icap")then Some n else None|_=>None end.
Definition YkfY:=Eval vm_compute in match region_quote(YkfX YkfW) (fun _ _=>None)YQo YCX with Some n=>n|None=>0 end.




Definition YkfZ row limit:=1+(YI Ye80+
(1+(YI Ye81+(1+(Ye7w row limit YCX+YI Ye7y))))).
Definition Ykfa:=region_quote(YkZC(YkfZ YkfY 4194304)) (counted_loop_extra YQo 2)YQo(Yh guestFn_update_builder_from_tx).
Definition Ykfb:=Eval vm_compute in match Ykfa with Some n=>n|None=>0 end.


Definition Ykfc:=6+Ykfb+YkfU.


Local Opaque YQo Ymv region_quote marked_regions YQo Ykfb YkfU YkfY YkfW YkfV YS8 YCX Yi5 YkZC YkfX counted_loop_extra.



Section Merge.
Variables(F:Type) (root:prog 64) (start:state 64 F).
Hypothesis Env:YiY root start YQo.




















End Merge.
End QdMY.

Module QdMZ.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition Ykfd m f:=if bool_decide(f=strlit "process_message_call")then Some m else if bool_decide(f=strlit "incorporate_tx_into_block")then Some Ykfc else YQo f.
Definition Ykfe m:=Ymv(Ykfd m)2(Yh guestFn_process_unchecked_system_transaction).
Definition Ykff m:=Yas0(Ykfd m)2 Yal.


Section Calls.
Local Opaque Ykfc Ys2 YhM Yal YQo Ymv Yas0.










End Calls.
Import Quc QhA Qo8 QcV QdM4 QaX.
 
Record merge_values(row:N):={message_value:N;merge_system:N;Ykfg:N;merge_requests:N;merge_transaction:N;
message_is:YaX(YbqZ(YkSf row YCM))(strlit "process_message_call")=Some message_value;
merge_system_is:Ykfe message_value=Some merge_system;merge_checked_is:checked_quote merge_system=Some Ykfg;
merge_requests_is:YkfC Ykfg=Some merge_requests;merge_transaction_is:Ykff message_value=Some merge_transaction}.


Definition Ykfh:N:=4370975787617106891708070726713954379485778114634314636890134713471056380.
Definition Ykfi:N:=4370975787617106891729547938333876570053228516816353720799125714213634800.
Definition Ykai:N:=Eval vm_compute in match checked_quote Ykfi with Some n=>n|None=>0 end.
Definition Ykfj:N:=Eval vm_compute in match YkfC Ykai with Some n=>n|None=>0 end.
Definition YcqR:N:=4371345827519064555645894303889118731916875863869830326061386297045917182.
Definition Ykfk:merge_values YkaO.
Proof. refine(Build_merge_values _ Ykfh Ykfi Ykai Ykfj YcqR _ _ _ _ _);vm_compute;reflexivity. Defined.
End QdMZ.

Module QdMa.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QxA QyV Qzh QdLU QdLQ QsD QmH QSw.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QbW Qat QbS QdMN QdLA QdL9 QdLM Qa5d Qa5e.

 
Definition Ykfl:list(mlstring*N):=(strlit "keccak256",YkUv)::(strlit "rlp_write_header",380)::(strlit "htab_set",YkRI)
::(strlit "logs_bloom",YkQx)::(strlit "taylor_exponential",YkTR)::(strlit "u256_div",4380867042020)::(strlit "u256_divmod",4380867041920)::(strlit "secp256k1_recover",261336857795280741362244793799120674793211)::(strlit "rlp_be_len",113)::(strlit "trie_lookup",trie_lookup_price)::Ykem.
Definition params_of f:=match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end.
Definition Ykfm c f p:=if bool_decide(f=strlit "encode_logs")then Yat1 8 c p else if bool_decide(f=strlit "tx_put_access_list")then Yat1 24 c p else Ymv c 2 p.
Definition Ykfn:list(mlstring*N):=[(strlit "decode_transaction",56341126927409727819568366515079486936941476800433610);
(strlit "decode_transaction_rlp",56341126927409727819568366515079486936941476800433596);
(strlit "decode_authorizations",79966380727048507807425634807718045370740);
(strlit "decode_blob_hashes",3054258610744624021940246236627115);
(strlit "decode_access_list",56341126927329761435787059396517107100725750975129900);
(strlit "tx_list_item",161745781229428);
(strlit "tx_bytes_item",161745781229428);
(strlit "tx_to_item",161745781229441);
(strlit "tx_fixed_bytes",161745781229433);
(strlit "tx_scalar_u256",1199038526536902084653);
(strlit "tx_scalar_word",368935043219972261778);
(strlit "tx_scalar_item",161745781229454);
(strlit "recover_sender_with_chain_id",1298114381719973300028483833144697634445601);
(strlit "sender_address_from_public_key",681693286642822);
(strlit "recover_transaction_public_key",1298114381719973300028483832463004347802665);
(strlit "signature_recovery_parameters",1036777523924692558666239038663883673009332);
(strlit "signing_hash_7702",172796253987448759777706506443980612168120);
(strlit "signing_hash_4844",172796253987448759777706506443980612168120);
(strlit "signing_hash_1559",172796253987448759777706506443980612168120);
(strlit "signing_hash_2930",172796253987448759777706506443980612168120);
(strlit "signing_hash_155",172796253987448759777706506443980612168120);
(strlit "signing_hash_pre155",172796253987448759777706506443980612168120);
(strlit "tx_signing_hash_mode",172796253987448759777706506443980612168115);
(strlit "u256_gt",68);
(strlit "encode_transaction",172796253987448759777706505766113235351024);
(strlit "tx_encode_generic",172796253987448759777706505766113235351020);
(strlit "tx_put_authorizations",81327485976406610513408613272914313339516);
(strlit "tx_put_blob_hashes",70575579410659254111263466258299);
(strlit "tx_put_access_list",91468767940466569802614944235795737719546);
(strlit "tx_put_to",3825909826066);
(strlit "tx_put_u256",1235931856764449784831);
(strlit "u256_to_be_min",1235931852938539958674);
(strlit "u256_limb",34);
(strlit "tx_encode_bound",40084774872170855659456);
(strlit "auth_list_payload_len",34753665834868795242671);
(strlit "auth_payload_len",1734);
(strlit "rlp_word_encoded_len",126);
(strlit "tx_u256_encoded_len",483);
(strlit "u256_byte_length",458);
(strlit "u256_bit_length",450);
(strlit "bit_length64",102);
(strlit "access_list_payload_len",5331109037302060416746);
(strlit "encode_receipt",274406345311735698301715424219036794206129);
(strlit "encode_logs",274406303609888140653926364661332754769251);
(strlit "rlp_finish_list",3825909826175);
(strlit "logs_encoded_bound",553402322211286548471);
(strlit "clear_account_preserving_balance",2187412622648722636570639784758199);
(strlit "compute_contract_address",350488822919677950361);
(strlit "rlp_encode_list_header",384);
(strlit "rlp_encode_bytes",3825909826051);
(strlit "set_account_balance",1093706311324933168738513697032979);
(strlit "increment_nonce",1093706311324933168738513697032984);
(strlit "check_transaction",80812733193883569042116727747028);
(strlit "validate_transaction",1033017669216408418899);
(strlit "calculate_intrinsic_cost",1033017669216408418791);
(strlit "create_ether",1093706311324933168738513697033042);
(strlit "modify_state_commit",1093706311323789467946654542836621);
(strlit "destroy_account",1093706311323789467888845978516799);
(strlit "destroy_storage",1093706311323789467832126087725211);
(strlit "jdel",6337635180394);
(strlit "acct_is_empty",1088673528228);
(strlit "set_account",56719890791579);
(strlit "jset",56719890791569);
(strlit "merge_tx_into_block",17571541114596034638715835984434530063534509034540849);
(strlit "htab_union_into",952555152518169138808732485776159);
(strlit "remove_storage_write",70575579403538810902579167366358);
(strlit "htab_del",1255862677366);
(strlit "add_storage_write",442721967382900997932);
(strlit "ws_storage_root_of",1143700630607164150364);
(strlit "stor_lookup",2511725354439);
(strlit "add_code_change",442721914488920031966);
(strlit "add_nonce_change",719423075594563306181);
(strlit "bal_remove_change",70575579403538810900067442011756);
(strlit "add_balance_change",442721914488920031960);
(strlit "bal_ensure_account",52893980967374);
(strlit "idx_start_account",1143700754289225162560);
(strlit "get_pre_tx_account",1143700683501145116139);
(strlit "ext_code_of",1143700853268117398578);
(strlit "get_code",65234873027958);
(strlit "ws_get_code",2344536205448);
(strlit "get_account",1143700788033244370610);
(strlit "get_account_optional",1143700788033244370478);
(strlit "get_pre_state_account_optional",1143700735139263404694);
(strlit "ws_get_account_optional",1143700630607164150350);
(strlit "decode_account_from_leaf",1143699139850593075372);
(strlit "rlp_item_total",24500330418307569382939775373337541214890);
(strlit "ws_account_leaf",1490756571074873);
(strlit "record_pre_state_read",51638118288557);
(strlit "calculate_blob_gas_price",80812733192315593074064617128665)].
Fixpoint free_layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>
match FLOOKUP Yi f with Some(_,(p,_))=>match Ykfm(listed(r++Ykfl))f p with Some m=>m<=?n|None=>false end|None=>false end&&free_layered r end.
Lemma Ykfo:free_layered Ykfn=true.
Proof. vm_compute;reflexivity. Qed.
Section Free.
Context {F:Type}.
Local Abbreviation env_ok:=(@Yds F).
Lemma Ykfp f n l ps p sh:env_ok(listed l) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->@Ycm F YI p n ->env_ok(listed((f,n)::l)).
Proof.
intros E D B g qs q rh m L Q;cbn[listed]in Q;destruct(bool_decide(g=f))eqn:T;[|exact(E _ _ _ _ _ L Q)].
apply bool_decide_spec in T;subst g;rewrite D in L;injection L as _<- _;injection Q as<-;exact B.
Qed.
Lemma Ykfq:env_ok(listed Ykem).
Proof. intros f ps p sh n D Q s r t k M E Nt W;exact(Ykes p s f ps p sh n D Q s r t k(reached_root _ _)M E Nt W). Qed.
Lemma recover_checked:FLOOKUP Yi(strlit "secp256k1_recover")=Some(params_of(strlit "secp256k1_recover"),(Yh guestFn_secp256k1_recover,One)) /\
YatX YatT YZb(strlit "secp256k1_recover")=Some 261336857795280741362244793799120674793211.
Proof. split;vm_compute;reflexivity. Qed.
Lemma Ykfr:FLOOKUP Yi(strlit "rlp_be_len")=Some(params_of(strlit "rlp_be_len"),(Yh guestFn_rlp_be_len,One)) /\YaX capped_prices(strlit "rlp_be_len")=Some 113.
Proof. split;vm_compute;reflexivity. Qed.
Lemma Ykfs:FLOOKUP Yi(strlit "logs_bloom")=Some(params_of(strlit "logs_bloom"),(Yh guestFn_logs_bloom,One)) /\
FLOOKUP Yi(strlit "taylor_exponential")=Some(params_of(strlit "taylor_exponential"),(Yh guestFn_taylor_exponential,Comb[One;One;One;One])) /\
FLOOKUP Yi(strlit "u256_div")=Some(params_of(strlit "u256_div"),(Yh guestFn_u256_div,Comb[One;One;One;One])) /\
exists sh,FLOOKUP Yi(strlit "u256_divmod")=Some(params_of(strlit "u256_divmod"),(Yh guestFn_u256_divmod,sh)).
Proof. refine(conj _(conj _(conj _ _)));[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem Ykft:env_ok(listed Ykfl).
Proof.
destruct recover_checked as(R1&R2);destruct Ykfr as(B1&B2);destruct Ykfs as(L1&T1&D1&sh&M1);unfold Ykfl.
repeat(eapply Ykfp;[|first[exact Ya67|exact YkUw|exact YeK1|exact Yker|exact L1|exact T1|exact D1|exact M1|exact R1|exact B1]|]).
all:first[exact Ykfq|exact keccak_price|exact YkUx|exact YkRK|exact(YkQy F)|exact(YkTS F)|exact(YkQn F)|exact(word_work F)
|exact(Yatc _ _ _ _ _ R1 R2)|exact(capped_prices_sound F _ _ _ _ _ B1 B2)|exact(trie_lookup_work F)].
Qed.
Lemma Ykfu c f ps p sh n:env_ok c ->FLOOKUP Yi f=Some(ps,(p,sh)) ->Ykfm c f p=Some n ->@Ycm F YI p n.
Proof.
intros E D Q;unfold Ykfm in Q;destruct(bool_decide(f=strlit "encode_logs"))eqn:A.
{ apply bool_decide_spec in A;subst f;rewrite log_decl in D;injection D as _<- _;exact(Yat4 _ _ E Q). }
destruct(bool_decide(f=strlit "tx_put_access_list"))eqn:B.
{ apply bool_decide_spec in B;subst f;rewrite access_decl in D;injection D as _<- _;exact(Yat3 _ _ E Q). }
exact(YaIb c 2 E _ _ Q).
Qed.
Lemma Ykfv l:free_layered l=true ->env_ok(listed(l++Ykfl)).
Proof.
intro L;induction l as[|[f n]r IH];[exact Ykft|].
cbn[free_layered]in L;apply Bool.andb_true_iff in L as[Q L];specialize(IH L).
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(Ykfm _ f p)as[m|]eqn:W;[|discriminate Q];apply N.leb_le in Q.
refine(Ykfp f n(r++Ykfl)ps p sh IH D _).
intros s r0 t k M E Nt K;exact(N.le_trans _ _ _(Ykfu _ f ps p sh m IH D W s r0 t k M E Nt K)Q).
Qed.
Theorem YLt:env_ok(listed(Ykfn++Ykfl)).
Proof. exact(Ykfv Ykfn Ykfo). Qed.
End Free.
End QdMa.

Module QdMb.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition restore_list:list(mlstring*N):=[(strlit "htab_set",YkRI);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match YdJ(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:YdJ(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=27073245761285128199.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbE.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(Ykfn++Ykfl)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Yds F(listed restore_list).
Proof.
unfold restore_list;refine(Ykfp _ _ _ _ _ _ _ set_declared YkRK).
refine(Ykfp _ _ _ _ _ _ _ del_declared(YLt _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed YdJ YkRI YaX.
Theorem set_loop_bound {F} (s t:state 64 F)r k:
mapped s ->evaluate(YFB,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YFB s=Some k ->k<=4+(4+restore_pass)*YDI s.
Proof.
intros M E Good W;refine(Ynt YI journal_guard journal_body
(fun st n=>mapped st/\n=YDI st)restore_pass _(YDI s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(Ye6 _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YDI st).
{ destruct(YapJ st v Guard Nz)as(snap&len&S&L&Less);unfold YDI,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(Yio journal_body eq_refl(dec_clock st)u _ Run).
+exists(YDI u);split;[exact(YapK(dec_clock st)u v Map Guard Nz Run)|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:
mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YDI s.
Proof.
intros M E Good W;change(evaluate(Seq YFB(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFB(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W;destruct(evaluate(YFB,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YDI s);lia.
- rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YDI s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbE ->YDI s<=YbE.
Proof. intros N Le;unfold YDI;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->
Yb2 QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(Yebb before initial Decl)as(Count&Cap).
destruct(YebW start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfJ0 start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfIs start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:YjF(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
End QdMb.

Module QdMc.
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

 
Definition list_table:=header_table|+ (strlit "decode_access_list",records_price) |+ (strlit "decode_blob_hashes",hashes_price) |+ (strlit "decode_authorizations",grants_price).
Definition Ykfw:=List.fold_left YkRa(List.map strlit["decode_transaction_rlp";"decode_transaction"])list_table.
Lemma Ykfx F:@Yds F(YaX Ykfw).
Proof.
unfold Ykfw;apply YkRe;unfold list_table.
refine(YmM _ _ _ _ _ _ _ authorizations_decl(grants_work F)).
refine(YmM _ _ _ _ _ _ _ hashes_decl(hashes_work F)).
exact(YmM _ _ _ _ _ _(YkTt F)access_decl(records_work F)).
Qed.
Local Transparent Yi guestAst.
Lemma transaction_decl:YlI(strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction)One.
Proof. look_up. Qed.
Lemma Ykfy:YlI(strlit "tx_is_blob") [(strlit "tx",One)] (Yh guestFn_tx_is_blob)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition Ybqi:N:=2736849966716626033607687.
Example YkSi:YaX Ykfw(strlit "decode_transaction")=Some Ybqi.
Proof. vm_compute;reflexivity. Qed.
Definition YbKJ(vs:list(panSem.v 64)):N:=match vs with[_;_;panSem.Val(Word n)]=>YkPV(w2n n)|_=>0 end.
Lemma Ykfz F:@spec_ok F(strlit "memeq") (priced YbKJ(fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkPY eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(YkPX a b n w kx kr Hx(fun v w' k H=>Hr v w' k H I)).
Qed.
Definition Ykg0:specs:=[(strlit "decode_transaction",Ygo Ybqi);(strlit "tx_is_blob",Ygo 100);(strlit "memeq",priced YbKJ(fun _ _=>True))].
Lemma Ykg1 F:@specs_ok F Ykg0.
Proof.
apply specs_cons;[exact(Yy1 F _ _ _ _ _ transaction_decl(Ykfx F _ _ _ _ _ transaction_decl YkSi))|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ Ykfy);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply Ykfz|apply specs_nil].
Qed.
Definition Ykg2:N:=2000.
Definition Ykg3:N:=Ybqi+Ykg2*2^63+10000.
Lemma same_known a b:YbKJ[a;b;ValWord(n2w 32)]=1820.
Proof. reflexivity. Qed.
Definition Ykg4(E:env)a0(l:env) (_:world) (a:N):Prop:=exists j v,j<2^63/\l=upd(strlit "j") (ValWord(n2w j)) (upd(strlit "k")v E) /\a<=a0+Ykg2*j.
Lemma Ykg5 F:@Ycm F YI(snd Yaly)Ykg3.
Proof.
refine(Ytw F Ykg0 60 _(List.map strlit["i";"k";"nvh";"vh";"txs"])_(Ykg1 F)_).
intros vs w L;destruct vs as[|i[|k[|nvh[|vh[|txs[|? ?]]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Ykg3).
assert(Hx:forall k,k<=Ykg3 ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Ykg3)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=Ykg3)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold Yaly,YJM,guestFn_is_valid_versioned_hashes,Ykg0;cbn[Yh body snd].
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,Ykg3 in*;lia).
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>apply(Yfk(Ykg4 E a))end.
{ exists 0;exists k;split;[reflexivity|split;[reflexivity|lia]]. }
intros l u b(j&v&Small& -> &Pay).
assert(Room:b<=Ybqi+Ykg2*2^63+5000)by(unfold after in*;change(2^63)with 9223372036854775808 in*;unfold Ykg2 in*;lia).
take Hx;[unfold after,Ykg3 in*;lia| |].
- apply Yvp in G;assert(Vj:w2n(n2w j:word 64)=j)by(apply small_word;unfold wrap;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkQr _ _ G ltac:(rewrite Vj;exact Small))as Next;rewrite Vj in Next.
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,Ykg3 in*;lia).
eexists(j+1),_;split;[exact Next|split;[rewrite plus_one;reflexivity|unfold after,Ykg2 in*;lia]].
- mwalk;try(apply Hx;unfold after,Ykg3 in*;lia).
Qed.
Definition Ykg6:N:=5356461770901080816666454415547595.


Definition Ykg7:N:=80812733203199172166202781434119.
Example slot_header_checked:YaX Ykfw(strlit "validate_header")=Some Ykg7.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykfw.


Definition Ykg8 f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Ykg6 else if bool_decide(f=strlit "validate_header")then Some Ykg7 else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc2f f.




Definition Ykg9:N:=5437274512607591911302557369678608.


Local Opaque Ykg8.




Local Transparent Ykg8.




Local Opaque Ykg8 Ykg9.


Import Qij QeM QeO Qlh Qo8 Qoq.
End QdMc.

Module QdMd.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QQ QdMZ QdMa QmV Qbi Qqf QbW Qaa Qat QbS QcV QhA Qo8 Quc QaX QG.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition full_lookup f:=match listed(Ykfn++Ykfl)f with Some n=>Some n|None=>YQo f end.
Definition YkgA m f:=if bool_decide(f=strlit "process_message_call")then Some m else if bool_decide(f=strlit "incorporate_tx_into_block")then Some Ykfc else full_lookup f.
Definition YkgB m:=Yas0(YkgA m)2 Yal.
Definition Yb42 t:=Ymv(fun f=>if bool_decide(f=strlit "process_transaction")then Some t else full_lookup f)1 Ydv.
Definition loop_price b:=(4+b)*(1+Yahj).
Lemma transaction_decl:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma priced_loop {F} root(start:state 64 F)b:Yb2 root start Ydv b ->Yb2 root start Yek(4+loop_price b).
Proof.
intros Price s r t k At M E Good Work.
assert(B:k<=4+(4+b)*(1+Yahh s)).
{ eapply(Ynt YI tx_guard Ydv
(fun st j=>mapped st/\reached root start Yek st/\j=1+Yahh st)b);
[|exact(conj M(conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u(Map&Visit& ->)G Nz Tick Step NT.
assert(Row:reached root start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEd Ydv eq_refl _ _ Step).
- exists(1+Yahh u);split;[pose proof(Yahi st u(proj2 Map)Step);lia|].
split;[exact(YQ _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold loop_price;pose proof(Yahk s);nia.
Qed.
Section Full.
Local Opaque Ykfc Ys2 YhM Yal Ydv YQo Ymv Yas0 Ykfn Ykfl listed.
Lemma full_env {F} root(start:state 64 F):YiY root start YQo ->YiY root start full_lookup.
Proof.
intros E f ps p sh n D Q;unfold full_lookup in Q;destruct(listed _ f)as[m|]eqn:L;[injection Q as<-|exact(E _ _ _ _ _ D Q)].
exact(Yfi root start _ _(YLt f ps p sh m D L)).
Qed.






End Full.
 
Record round_values(row:N):={round_message:N;round_system:N;round_checked:N;round_requests:N;round_transaction:N;round_iteration:N;
round_message_is:YaX(YbqZ(YkSf row YCM))(strlit "process_message_call")=Some round_message;
round_system_is:Ykfe round_message=Some round_system;round_checked_is:checked_quote round_system=Some round_checked;
round_requests_is:YkfC round_checked=Some round_requests;round_transaction_is:YkgB round_message=Some round_transaction;
round_iteration_is:Yb42 round_transaction=Some round_iteration}.
End QdMd.

Module QdMe.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QQ QdMZ QdMa QmV Qbi Qqf QbW Qaa Qat QbS QcV QhA Qo8 QaX QG QdMd QG5 QAQ Qa5l Qa5m QbK Qa5C QSw Qa3S Q7k Quc.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition YkgC:list(mlstring*N):=(strlit "compute_jumpdests",5856480360445)::(strlit "state_restore",675953420154443502297263307556)::(strlit "frame_open",5856480364847)::Ykfn++Ykfl.
Definition YkgD c f p:=if bool_decide(f=strlit "set_delegation")then match Ymv c 2 YEC with Some i=>normal_quote_using(YauP i)c p|None=>None end else Ymv c 2 p.
Definition YkgE:list(mlstring*N):=[(strlit "set_delegation",67740600621004221777058060383492414165919374006394);
(strlit "set_code",1093706311324933169474189638170002);
(strlit "acct_copy",3825909825731);
(strlit "get_pre_state_account",1143700735139263404826);
(strlit "acct_empty",122);
(strlit "acct_new",112);
(strlit "charge_gas",33);
(strlit "htab_has",1255862677188);
(strlit "charge_state_gas",82);
(strlit "add_sat",13);
(strlit "account_exists",1143700788033244370489);
(strlit "validate_authorization_checks",1143700853268117398644);
(strlit "is_valid_delegation",36);
(strlit "warm_address",51638118288557);
(strlit "recover_authority",261336857795280741363831215156672179345938);
(strlit "rlp_list_header_len",128);
(strlit "rlp_header_len",126);
(strlit "rlp_put_u256",1235931856764449784831);
(strlit "heap_release",5);
(strlit "heap_mark",2);
(strlit "u256_lt",65);
(strlit "u256_fits_word",15);
(strlit "u256_is_zero",17);
(strlit "htab_new",441);
(strlit "alloc",84);
(strlit "trap_with",26)].
Fixpoint root_layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>
match FLOOKUP Yi f with Some(_,(p,_))=>match YkgD(listed(r++YkgC))f p with Some m=>m<=?n|None=>false end|None=>false end&&root_layered r end.


Definition root_base st dr:list(mlstring*N):=(strlit "frame_start",st)::(strlit "run_frames",dr)::YkgE++YkgC.
Definition YkgF(l:list(mlstring*N))f:=match FLOOKUP Yi f with Some(_,(p,_))=>match Ymv(listed l)2 p with Some n=>(f,n)::l|None=>l end|None=>l end.
Definition YkgG:=List.map strlit["htab_get";"ws_account_has_storage";"account_has_storage";"account_deployable";"state_snapshot";"mark_account_created";"frame_state_gas_used";"is_account_alive";"get_delegated_code_address";"is_warm_address";"prepare_dispatch";"depth0_prepare";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt";"process_message";"ceil32";"words_of";"create_finish";"process_create_message"].
Definition YkgH st dr:=List.fold_left YkgF YkgG(root_base st dr).
Definition YkgI st dr:=Ymv(listed(YkgH st dr))2 message_body.
Lemma YkgJ:FLOOKUP Yi(strlit "compute_jumpdests")=Some(params_of(strlit "compute_jumpdests"),(Yh guestFn_compute_jumpdests,One)) /\
FLOOKUP Yi(strlit "state_restore")=Some(params_of(strlit "state_restore"),(Yh guestFn_state_restore,One)) /\
FLOOKUP Yi(strlit "frame_open")=Some(params_of(strlit "frame_open"),(Yh guestFn_frame_open,One)) /\
FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)) /\
FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)) /\
FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)).
Proof. refine(conj _(conj _(conj _(conj _(conj _ _)))));vm_compute;reflexivity. Qed.
Lemma YkgK:Yagr=5856480360445/\YapW=675953420154443502297263307556.
Proof. split;vm_compute;reflexivity. Qed.
Section Root.
Local Opaque Ykfn Ykfl YkgE listed Ymv Yi.
Context {F:Type}.
Lemma YkgL:@Yds F(listed YkgC).
Proof.
destruct YkgJ as(J&R&O&_);destruct YkgK as(Jv&Rv);unfold YkgC.
refine(Ykfp _ _ _ _ _ _(Ykfp _ _ _ _ _ _(Ykfp _ _ _ _ _ _ YLt O _)R _)J _).
- exact(Yagx _ _ _ _ _ O(f_equal snd checked_constructor_prices)).
- rewrite<-Rv;exact YapX.
- rewrite<-Jv;exact Yags.
Qed.




Variable root:prog 64. Variable start:state 64 F.






End Root.


 
Record start_values(row st:N):={start_message:N;start_system:N;start_checked:N;start_requests:N;start_transaction:N;start_iteration:N;
start_message_is:YkgI st(YkSf row YCM)=Some start_message;
start_system_is:Ykfe start_message=Some start_system;start_checked_is:checked_quote start_system=Some start_checked;
start_requests_is:YkfC start_checked=Some start_requests;start_transaction_is:YkgB start_message=Some start_transaction;
start_iteration_is:Yb42 start_transaction=Some start_iteration}.
End QdMe.

Module Qfp.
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
Section Rate.
Context {F:Type}.
Variable C:N.
Definition owed(r:option(panSem.result 64)) (t:state 64 F):=if resumes r then C*room t else 0.
Definition Yfx(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k+owed r t<=b+C*room s/\(resumes r=true ->has_heap t).
Definition Yb7 root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Yfx s p b.
Lemma YDg(s:state 64 F)hp:FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->room s=1+(w2n Yz-w2n hp).
Proof.
intros H B;unfold room,Ysq;rewrite H.
change(1+(if w2n hp<=?w2n Yz then w2n Yz-w2n hp else 1+w2n Yz)=1+(w2n Yz-w2n hp)).
destruct(N.leb_spec(w2n hp) (w2n Yz));[reflexivity|lia].
Qed.
Lemma YkgM low(s:state 64 F):YaJ low(globals s) ->exists hp:word 64,YaJ(w2n hp)(globals s) /\room s=1+(w2n Yz-w2n hp).
Proof.
intros(hp&H&B);exists hp;split;[exists hp;split;[exact H|lia]|].
rewrite(YDg s hp H(proj2 B));reflexivity.
Qed.
Lemma YkgN hp(t:state 64 F):YaJ hp(globals t) ->room t<=1+(w2n Yz-hp).
Proof.
intros(h&H&B);rewrite(YDg t h H(proj2 B));lia.
Qed.
Lemma YkgO r:resumes r=true ->Y7e r.
Proof. destruct r as[[]|];cbn;intros;try discriminate;exact I. Qed.
Lemma YhK p(s t:state 64 F)r:floor_ok p=true ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->resumes r=true ->room t<=room s/\has_heap t.
Proof.
intros Ok M(low&H)E R;unfold floor_ok in Ok;apply andb_true_iff in Ok as[Ok No];apply andb_true_iff in Ok as[Marks Pure].
destruct(YkgM low s H)as(hp&Hp& ->).
pose proof(YU5 p s t(w2n hp)r(proj1 M)Marks Pure No Hp E(YkgO r R))as T.
split;[exact(YkgN _ t T)|exists(w2n hp);exact T].
Qed.
Lemma YzW root(start:state 64 F)p b:floor_ok p=true ->Yb2 root start p b ->Yb7 root start p b.
Proof.
intros Ok B s Re M H r t k E Nt W;pose proof(B s r t k Re M E Nt W)as Le.
split;[|intro R;exact(proj2(YhK p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YhK p s t r Ok M H E R));nia|lia].
Qed.
Lemma YkgP root(start:state 64 F)p a b:Yb7 root start p a ->a<=b ->Yb7 root start p b.
Proof. intros P L s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);split;[lia|exact Y]. Qed.
Lemma YkgQ root(start:state 64 F)p b:Yb7 root start p b ->
forall s r t k,reached root start p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=b+C*room s.
Proof. intros P s r t k Re M H E Nt W;destruct(P s Re M H r t k E Nt W);lia. Qed.
 
Lemma paid_dec root(start:state 64 F)key sh e q n:Yb7 root start q n ->Yb7 root start(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Yb7 root start p a ->Yb7 root start q b ->Yb7 root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YkgR root(start:state 64 F)e p q a b:Yb7 root start p a ->Yb7 root start q b ->
Yb7 root start(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite<-?Ybb in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaN YI q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(YaN YI p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Lemma YkgS root(start:state 64 F)key sh f args q a b:
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb7 root start body a) ->Yb7 root start q b ->
Yb7 root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb7 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;
try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed o2 ?w]=>change(owed o2 w)with(owed o2 y)end;nia|exact Y2].
Qed.


Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _<= ?rhs=>change(l+c*room z<=rhs)end;rewrite ?N.add_0_r;nia.
Lemma paid_call root(start:state 64 F)kind f args a b:
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb7 root start body a) ->YhI(panLang.Call kind f args)=true ->
(forall dst tag key h,kind=Some(dst,Some(tag,(key,h))) ->Yb7 root start h b) ->
Yb7 root start(panLang.Call kind f args) (YI(panLang.Call kind f args)+(a+b)).
Proof.
intros P Pure Hd s Re M H r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb7 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes]in X;
try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YI(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold YhI in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayz]in D;apply bool_decide_spec in D;congruence. }
destruct(YkgM low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed _ ?u]=>assert(Au:YaJ(w2n hp)(globals u))by
(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);
pose proof(YkgN _ u Au)as Ru end.
split;[cbn[owed resumes];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;
try solve[injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(bool_decide(eid=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|
injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?Ybb in W.
lazymatch type of E with evaluate(_,?entry)=_=>
destruct(YaN YI handler entry)as[h Hw];
destruct(Hd _ _ _ _ eq_refl entry(reached_child _ _ _ _ _ _ Re(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))Mz(Y eq_refl)_ _ h E good Hw)as(X2&Y2);
change(room entry)with(room z)in X2;
change(source_work YI handler entry)with(source_work YI handler entry)in W;rewrite Hw in W end.
injection W as<-;split;[nia|exact Y2].
Qed.
 
Theorem paid_rounds root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price:Yb7 root start body price ->
(forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->
forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->
Yfx s(While g body) (YI(While g body)+(YI(While g body)+price)*n).
Proof.
intros Pay step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaN YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;cbn[owed resumes]in X;
try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next);
destruct(YaN YI(While g body)u)as[h Hw];
destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);
rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
 
Section Quote.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Fixpoint uses(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>uses a||uses b
|Dec _ _ _ b|While _ b=>uses b
|DecCall _ _ f _ b=>match rate f with Some _=>true|None=>uses b end
|panLang.Call kind f _=>match rate f with Some _=>true|None=>match kind with Some(_,Some(_,(_,h)))=>uses h|_=>false end end
|_=>false end.
Definition YkgT f:option N:=match rate f with Some n=>Some n|None=>
match FLOOKUP Yi f with Some(_,(b,_))=>if floor_ok b then prices f else None|None=>None end end.
Definition plus(a b:option N):option N:=match a,b with Some x,Some y=>Some(x+y)|_,_=>None end.
Fixpoint rate_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>
if uses p then match p with
|Seq a b=>plus(Some 1) (plus(rate_quote fuel a) (rate_quote fuel b))
|If _ a b=>match rate_quote fuel a,rate_quote fuel b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus(Some(YI p)) (rate_quote fuel b)
|DecCall _ _ f _ b=>plus(Some(YI p)) (plus(YkgT f) (rate_quote fuel b))
|panLang.Call kind f _=>if YhI p then plus(Some(YI p)) (plus(YkgT f)
match kind with Some(_,Some(_,(_,h)))=>rate_quote fuel h|_=>Some 0 end)else None
|_=>None end
else if floor_ok p then plain p else None end.
Lemma YiR a b n:plus a b=Some n ->exists x y,a=Some x/\b=Some y/\n=x+y.
Proof. destruct a as[x|],b as[y|];cbn;intro H;try discriminate;injection H as<-;eauto. Qed.
Variables(root:prog 64) (start:state 64 F).
Variable YUU:forall p n,plain p=Some n ->Yb2 root start p n.
Variable prices_ok:YiY root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Yb7 root start body n.
Lemma Y2v f n:YkgT f=Some n ->forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb7 root start body n.
Proof.
unfold YkgT;intros Q ps body rt D;destruct(rate f)as[x|]eqn:R;[injection Q as<-;exact(rate_ok f ps body rt x D R)|].
rewrite D in Q;destruct(floor_ok body)eqn:Fl;[|discriminate Q];exact(YzW root start body n Fl(prices_ok f ps body rt n D Q)).
Qed.
Theorem YkgU fuel:forall p n,rate_quote fuel p=Some n ->Yb7 root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|cbn[rate_quote]in Q].
destruct(uses p);[|destruct(floor_ok p)eqn:Fl;[exact(YzW root start p n Fl(YUU p n Q))|discriminate Q]].
destruct p;try discriminate Q.
- apply YiR in Q as(x&y& [= <-] &Q& ->);exact(paid_dec _ _ _ _ _ _ _(IH _ _ Q)).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->);exact(paid_seq _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(rate_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(rate_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgR _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
refine(paid_call _ _ _ _ _ _ _(Y2v _ _ Qa)Pure _);intros dst tag key h ->;exact(IH _ _ Qb).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
exact(YkgS _ _ _ _ _ _ _ _ _(Y2v _ _ Qa) (IH _ _ Qb)).
Qed.
End Quote.
End Rate.
End Qfp.

Module QdMf.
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
 
Definition heap_at {F}(s:state 64 F)(h:word 64):=Yo s h/\aligned 3 h/\sourceBase<=w2n h<=w2n Yz.
Definition Yau stride half:=88+(2*half+1)*(stride+40).
Lemma YkgV {F}(s t:state 64 F)h:globals s=globals t ->heap_at s h ->heap_at t h.
Proof. intros E(H&R);split;[unfold Yo in*;rewrite<-E;exact H|exact R]. Qed.

Theorem YkgW {F}(s t:state 64 F)tab size stride half ret:
mapped s ->heap_at s tab ->YbnJ size stride half=true ->Ya s(strlit "key_len")(n2w size) ->
Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_at t stop/\w2n tab+Yau stride half<=w2n stop.
Proof.
intros M(Hp&Al&Low&Hi)Ok Key Cap Run.
destruct(Y1S s t tab size stride half ret M Hp Low Hi Al Ok Key Cap Run)as(_&stop&Ptr&A&B&Empty).
apply bool_decide_spec in Ok as(Min&Fit&Str&W&Size).
assert(Raw:w2n(n2w(2*half):word 64)=2*half)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YaaG s t tab _ _ ret(proj1 M)Hp Hi Key Cap ltac:(rewrite Raw;lia)Run)as(_&nodes&order&_&_&_&_&_&_&_&_&Capacity&_).
rewrite Raw,N.max_r in Capacity by lia.
destruct Empty as(ks&ns&ord&h& ((R1&R2&R3) &K1&K2&_) &Header&_&_&_&_&_&End&_).
destruct(Header 80(n2w(2*h))ltac:(tauto))as(_&Cell).
rewrite Cell in Capacity;apply(f_equal(fun v=>match v with panSem.Word w=>w2n w end))in Capacity;cbv beta iota in Capacity.
pose proof(w2n_lt stop)as Bs;rewrite Raw,w2n_n2w,N.mod_small in Capacity by lia.
exists stop;split;[split;[exact Ptr|split;[exact A|lia]]|].
unfold Yau;assert(h=half)by lia;subst h;lia.
Qed.

Definition grows {F} n(p:prog 64):=forall(s t:state 64 F)h ret,
mapped s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists h',heap_at t h' /\w2n h+n<=w2n h'.
Lemma YkgX:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkgY {F} n name row q:@grows F n q ->@grows F n(Seq(YbnM name row)q).
Proof.
intros IH s t h ret M H Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Tail).
pose proof(proj2(Ybj _ _ _ _ Write))as G.
exact(IH u t h ret(YQ _ _ _ _ Write M) (YkgV s u h(eq_sym G)H)Tail).
Qed.
Lemma YkgZ {F} n name row q:YbnJ(record_key_size row)(record_stride row)(record_half row)=true ->
@grows F n q ->@grows F(Yau(record_stride row)(record_half row)+n)(YbnR name row q).
Proof.
intros Ok IH s t h ret M H Run;unfold YbnR in Run.
destruct(YaD(YbnK(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid&New&Tail).
destruct(Yc1 s mid(Some(strlit "t"))_ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &E&Frame&Loc).
cbn[YGv extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkgX in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(YkgW en fin h _ _ _ v M H Ok eq_refl eq_refl E)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgV fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(YkgY n name row q IH mid t h1 ret(YQ _ _ _ _ New M)Hm Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Lemma Ykga {F} n name row q:YbnJ(record_key_size row)(record_stride row)(record_half row)=true ->
@grows F n q ->@grows F(Yau(record_stride row)(record_half row)+n)(YbnX name row q).
Proof.
intros Ok IH s t h ret M H Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&p&ls&sh&v&fin&last&A&L&New&Tail& ->).
cbn[YGv extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkgX in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkgW en fin h _ _ _ v M H Ok eq_refl eq_refl New)as(h1&H1&G1).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
destruct(YkgY n name row q IH pre last h1 ret(YQ _ _ _ _ New M)H1 Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Lemma Ykgb {F}:@grows F 0 YcET.
Proof.
intros s t h ret M H Run;exists h;split;[|lia].
destruct(YaD(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
destruct H as(P&R);split;[|exact R].
change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0)))(strlit "heap_ptr")=Some(ValWord h));rewrite FLOOKUP_UPDATE;exact P.
Qed.
Theorem Ykgc {F}:@grows F 21928 YcEU.
Proof.
change 21928 with(Yau 24 32+(Yau 24 32+(Yau 56 32+(Yau 24 8+(Yau 56 8+(Yau 32 8+(Yau 24 8+(Yau 56 8+0)))))))).
unfold YcEU,tx_rows;cbn[fold_right].
apply(Ykga _(strlit "ts")(Build_record_table 8 20 24 32));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 16 20 24 32));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 24 52 56 32));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 32 20 24 8));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 40 52 56 8));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 48 32 32 8));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 56 20 24 8));[vm_compute;reflexivity|].
apply(YkgZ _(strlit "ts")(Build_record_table 64 52 56 8));[vm_compute;reflexivity|].
apply Ykgb.
Qed.

 
Definition Ykgd(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Theorem Ykge {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start Ydv u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR Ykgd start u Ydv lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma Ykgf:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)).
Proof. vm_compute;reflexivity. Qed.
Definition row_bytes:=22000.
Theorem Ykgg {F}(s t:state 64 F)h fp sp ret:mapped s ->YaL s h fp sp ->YbI h fp sp ->
evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->exists h',heap_at t h' /\w2n h+row_bytes<=w2n h'.
Proof.
intros M Ptr O E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[panLang.Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDI,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD first YbDI s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YAw _ _ _ _(dec_clock s)z h fp sp v(proj1 M)Ptr O L Call)as(-> &Room&Q&Ok&Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
assert(Pb:YaL bound(Yab h(n2w 72))fp sp)by(apply(YbDH(set_locals(locals s)z)ts_key(ValWord h));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64))with 72 in Room.
rewrite tx_initializer_shape in Finish.
destruct(YcO _ _ _ _ _ _ Finish)as(mid&Store&Tail).
destruct(Ybj _ _ _ _ Store)as(_&G).
destruct Pb as(Heap&_);destruct Ok as(Low&Limit&_&_&_&A&_).
assert(Hm:heap_at mid(Yab h(n2w 72))).
{ split;[unfold Yo;rewrite G;exact Heap|split;[exact A|split;[exact Low|exact Limit]]]. }
destruct(Ykgc mid t _ ret(YQ _ _ _ _ Store Mb)Hm Tail)as(h' &H' &Grow).
exists h';split;[exact H'|unfold row_bytes;lia].
Qed.
Theorem body_grows {F}(s t:state 64 F)h fp sp ret:mapped s ->YaL s h fp sp ->YbI h fp sp ->
evaluate(Yal,s)=(Some(panSem.Return ret),t) ->
exists h',Yo t h' /\w2n h+row_bytes<=w2n h'<=w2n Yz.
Proof.
intros M Ptr O E.
change(evaluate(Seq Qc1.fresh_tx_call(Yde false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Qc1.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Yc1 s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),Ykgf in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ykgg en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgV fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(Yho(Yde false)mid t(w2n h1)ret(proj1(YQ _ _ _ _ New M))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) (ex_intro _ h1(conj(proj1 Hm)(conj(N.le_refl _)(proj2(proj2(proj2 Hm))))))Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Definition YQr {F}(s:state 64 F):N:=match FLOOKUP(globals s)(strlit "heap_ptr")with Some(Val(panSem.Word h))=>w2n h|_=>0 end.
Lemma Ykgh {F}(s:state 64 F)h:Yo s h ->YQr s=w2n h.
Proof. unfold Yo,YQr;intros ->;reflexivity. Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Ydv st ->evaluate(Ydv,st)=(None,u) ->
sourceBase<=YQr st/\YQr st+row_bytes<=YQr u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykge start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yo st h)in Ph.
destruct(YaN YI Ydv st)as(k&W).
destruct(Yahe st u k(proj1 Ms)Run W)as
(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
destruct(Yho(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkYz start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows entry z h1 fp2 sp2 rv(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgh _ _ Ph),(Ykgh _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQr s))/row_bytes.
Definition heap_rows:=11439.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/22000);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQr s ->YQr s+row_bytes<=YQr u<=w2n Yz ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQr u)1 22000)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End QdMf.

Module QdMg.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QQ QdMZ QdMa QmV Qbi Qqf QbW Qaa Qat QbS QcV QhA Qo8 Quc QaX QG QdMd QdMf.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 


Section Full.
Local Opaque Ykfc Ys2 YhM Yal Ydv YQo Ymv Yas0 Ykfn Ykfl listed.


End Full.
 
End QdMg.

Module Qld.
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
 
Definition Ykgi C b:=heap_loop_price b+C*2952790018.
Lemma room_cap {F} (s:state 64 F):room s<=2952790018.
Proof. unfold room;pose proof(QeS.Yb6S(globals s));lia. Qed.


Theorem Ykgj {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv b ->Yb2 QG.entry_call start Yek(4+Ykgi C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start Ydv u ->has_heap u).
{ intros u Ru;destruct(Ykge start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yao tx_guard s)eqn:En.
2:{ change Yek with(While tx_guard Ydv)in Work;rewrite Ybb in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Hs:has_heap s).
{ unfold Yao in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
refine(Body(dec_clock s) (reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck))).
intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
destruct(paid_rounds C QG.entry_call start tx_guard Ydv(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEd Ydv eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Ydv))with 4 in X.
pose proof(heap_rank_cap s);pose proof(room_cap s).
unfold Ykgi,heap_loop_price;nia.
Qed.
 
Definition YFT C p b:=covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0)p b).


Theorem Ykgk C b:YFT C Ydv b ->phase_ok Transactions(Ykgi C b).
Proof.
intros Price;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
exact(Ykgj(set_clock k s0)C b M B U P Row).
Qed.
 
Definition Yeh {F} C root(start:state 64 F) (rate:mlstring ->option N):=forall f ps body rt n,
FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Yb7 C root start body n.
Definition Ycq(l:list(mlstring*N))f:option N:=match List.find(fun a=>bool_decide(fst a=f))l with Some a=>Some(snd a)|None=>None end.
Definition paid_quote(c:mlstring ->option N)l p:=rate_quote(Ymv c 2)c(Ycq l)400%nat p.
Fixpoint paid_table(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match paid_quote c l p with Some n=>paid_table c((f,n)::l)fs|None=>None end|None=>None end end.
Lemma YHV {F} C root(start:state 64 F)l f n:Yeh C root start(Ycq l) ->
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb7 C root start body n) ->Yeh C root start(Ycq((f,n)::l)).
Proof.
intros E P g ps body rt m D Q;unfold Ycq in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:Eq;[|exact(E g ps body rt m D Q)].
apply bool_decide_spec in Eq;subst g;injection Q as<-;exact(P ps body rt D).
Qed.
Local Opaque rate_quote Ymv Ycq.
Lemma paid_quote_ok {F} C root(start:state 64 F)c l p n:YiY root start c ->Yeh C root start(Ycq l) ->paid_quote c l p=Some n ->Yb7 C root start p n.
Proof. intros E R Q;unfold paid_quote in Q;exact(YkgU C(Ymv c 2)c(Ycq l)root start(fun q m W=>YWv _ _ _ 2 E q m W)E R 400%nat p n Q). Qed.
Theorem Ykgl {F} C root(start:state 64 F)c names:YiY root start c ->forall l m,Yeh C root start(Ycq l) ->
paid_table c l names=Some m ->Yeh C root start(Ycq m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[paid_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(paid_quote c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ m _ Q);refine(YHV C root start l f n R _).
intros ps0 body rt D0;rewrite D in D0;injection D0 as _<- _;exact(paid_quote_ok C root start c l p n E R W).
Qed.
End Qld.

Module QdMh.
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
Import QG Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D Qbc QzH Qaw QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY QaE Qqo Qc7 Qnn Qbm QDS Qiu QnH Qc4 QaJ Qgw Qa4 QfU Qu5 QbW Qat QN QT QU QQ QaX QJ QAQ Qvl QbK QhI QkL QNi Qpw Qyf QmM QxR Qyc QwV QJu Qrp QB5 QsL QeM QeO Qlh QdMK QNI QyV QdML QdMb QEM QcV QbS QEA QdLi QdL9 QdME QdMc QdLK QdLk QdMa QdMe QoW QkJ Qc2 QK9 QtV QxY Qfp Qld.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate guestAst panSem.evaluate evaluate_decls.
 
Definition Ykgm:list(mlstring*N):=((strlit "u256_mod",mod_price)::(strlit "u256_mulmod",Ykcc)::(strlit "u256_addmod",Ykcc)::(strlit "fn_mul",Ykcf)::(strlit "u256_divmod",YkQl)::(strlit "u256_div",YkQm)::
(strlit "decode_transaction",Ybqi)::(strlit "decode_access_list",records_price)::(strlit "decode_blob_hashes",hashes_price)::(strlit "decode_authorizations",grants_price)::
(strlit "tx_put_access_list",YkYC)::(strlit "tx_put_blob_hashes",YkY7)::(strlit "tx_put_authorizations",YkYA)::Ykde)%list.
Definition least(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Definition Ykgn(a b c:list(mlstring*N))f:option N:=least(Ycq a f) (least(sharp_listed b f) (QdMN.listed c f)).
Definition Ykgo(m:Yox)f(o:option N):Yox:=match o with Some n=>m|+ (f,n)|None=>m end.
Definition Ykgp names a b c:Yox:=List.fold_left(fun m f=>Ykgo m f(Ykgn a b c f))names Ykap.
Definition Ykgq(sm m:Yox)f:option N:=match FLOOKUP Yi f with None=>None|Some(ps,(p,_))=>
least(YaX sm f) (least(Ymv(YaX m)2 p) (least(traversal_quote f ps(YaX m)p) (cell_body m p)))end.
Definition Ykgr sm(m:Yox)f:Yox:=Ykgo m f(Ykgq sm m f).
Definition Ykgs names(sm:Yox):Yox:=List.fold_left(Ykgr sm)names Ykap.
Definition Ykgt:list mlstring:=List.map strlit["trap_with";"alloc";"memzero";"htab_new";"state_fresh_tx";"rlp_be_len";"rlp_header_len";"rlp_list_header_len";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";"rlp_put_be";"rlp_encode_word";"heap_mark";"u256_limb";"u256_to_be_min";"rlp_write_header";"memcpy";"rlp_encode_bytes";"heap_release";"tx_put_u256";"tx_put_to";"rlp_encode_list_header";"tx_put_access_list";"tx_put_blob_hashes";"tx_put_authorizations";"tx_encode_generic";"encode_transaction";"u256_fits_word";"u256_sub";"u256_shr";"tx_chain_id";"u256_is_zero";"u256_lt";"u256_gt";"keccak_f1600";"keccak_absorb_block";"keccak256";"tx_signing_hash_mode";"signing_hash_pre155";"u256_add";"u256_eq";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"u256_add_carry";"secp_accel_modmul_p";"fp_sqr";"fp_mul";"fp_add";"secp_accel_fp_pow4";"fp_sqrt";"fp_neg";"ec_set_affine";"secp256k1_decompress_r";"bswap64";"u256_from_be";"secp_accel_modmul_n";"fn_mul";"secp_accel_fn_pow4";"fn_inv";"ec_set_infinity";"ec_double";"u256_bit";"fp_inv";"secp_accel_normalize";"secp_accel_init_block";"secp256k1_init";"ec_add_affine";"ec_mul";"fp_sub";"ec_add";"max";"ec_is_infinity";"ec_mul2";"ec_to_affine";"st_be32";"st_be64";"u256_to_be32";"secp256k1_recover";"recover_transaction_public_key";"sender_address_from_public_key";"recover_sender_with_chain_id";"count_tokens_in_data";"memeq";"calculate_intrinsic_cost";"validate_transaction";"min";"calculate_total_blob_gas";"htab_hash";"htab_find_slot";"htab_insert_raw";"htab_grow";"htab_set";"htab_get";"record_pre_state_read";"key_to_nibbles";"mpt_fail";"trie_walk";"trie_lookup";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";"scratch_alloc";"_rlp_validate_items_body";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"mul64x64";"u256_mul_full";"fee_mul";"u256_from_word";"u256_mul";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"sk_make";"nodedb_lookup";"ws_get_code";"get_code";"is_valid_delegation";"check_transaction";"acct_copy";"jset";"set_account";"acct_is_empty";"htab_slot";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"increment_nonce";"set_account_balance";"te_new";"tx_has_access_list";"tx_is_blob";"tx_is_setcode";"msg_new";"compute_contract_address";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"state_snapshot";"mark_account_created";"frame_mem_mark";"frame_mem_alloc";"compute_jumpdests";"lst_new_scratch";"htab_new_scratch";"htab_count";"frame_new";"frame_open";"rlp_put_u256";"recover_authority";"warm_address";"validate_authorization_checks";"account_exists";"add_sat";"charge_state_gas";"htab_has";"charge_gas";"get_pre_state_account";"set_code";"set_delegation";"frame_state_gas_used";"is_account_alive";"ext_code_of";"get_delegated_code_address";"is_warm_address";"prepare_dispatch";"depth0_prepare";"frame_mem_release";"state_restore";"refill_frame_state_gas";"frame_halt";"frame_start";"run_frames";"process_message";"ceil32";"words_of";"create_finish";"process_create_message";"process_message_call";"udiv";"udiv_small5";"create_ether";"lst_new";"logs_encoded_bound";"add_to_bloom";"logs_bloom";"rlp_finish_list";"encode_logs";"encode_receipt";"lst_push";"clear_account_preserving_balance";"st_le32";"st_le64";"get_pre_tx_account";"idx_start_account";"bal_ensure_account";"lst_upsert_idx";"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"add_code_change";"stor_lookup";"compact_to_nibbles";"node_new_leaf";"node_new_branch";"_decode_step";"node_new_hashed";"_resolve_step";"node_new_ext";"_decode_witness_node_body";"_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage";"add_storage_write";"remove_storage_write";"update_builder_from_tx";"htab_union_into";"merge_tx_into_block";"incorporate_tx_into_block";"process_transaction";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"process_withdrawals"].
Definition Ykgu:Yox:=Ykgs Ykgt(Ykgp Ykgt Ykgm QEA.sharp_rows YkgC).
Definition Ykgv(m:Yox)names:list N:=List.map(fun f=>match YaX m f with Some n=>n|None=>0 end)names.
Definition Ykgw:list N:=Eval vm_compute in Ykgv Ykgu Ykgt.
Definition Ykgx:list(mlstring*N):=List.filter(fun a=>negb(snd a=?0)) (List.combine Ykgt Ykgw).
Definition Ykgy(m:Yox)l:bool:=List.forallb(Ykdf(YaX m))l.
Lemma Ykgz:Ykgy Ykgu Ykgx=true.
Proof. vm_compute;reflexivity. Qed.
Section Fine.
Context {F:Type}.
Local Opaque Ykap Yi Ykde QEA.sharp_rows YkgC Ymv traversal_quote cell_body Ykgx Ykgu Ykgt.
Lemma Ykh0(a b:mlstring ->option N):@Yds F a ->@Yds F b ->@Yds F(fun f=>least(a f) (b f)).
Proof.
intros A B f ps p sh n D Q;destruct(a f)as[x|]eqn:X,(b f)as[y|]eqn:Y;cbn[least]in Q;try discriminate Q;injection Q as<-.
- destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A f ps p sh x D X)|exact(B f ps p sh y D Y)].
- exact(A f ps p sh x D X).
- exact(B f ps p sh y D Y).
Qed.
Lemma Ykh1 p(a b:option N)n:(forall x,a=Some x ->@Ycm F YI p x) ->(forall x,b=Some x ->@Ycm F YI p x) ->least a b=Some n ->@Ycm F YI p n.
Proof.
intros A B Q;destruct a as[x|],b as[y|];cbn[least]in Q;try discriminate Q;injection Q as<-;auto.
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];auto.
Qed.
Lemma Ykh2 l:List.Forall(@YNL F)l ->@Yds F(Ycq l).
Proof.
intros G f ps p sh n D Q;unfold Ycq in Q;destruct(List.find _ l)as[[g m]|]eqn:E;[|discriminate Q];injection Q as<-.
apply List.find_some in E as[In Eq];cbn[fst]in Eq;apply bool_decide_spec in Eq;subst g.
exact(proj1(List.Forall_forall _ _)G _ In ps p sh D).
Qed.
Lemma known f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->@Ycm F YI p n ->@YNL F(strlit f,n).
Proof. intros D B ps q sh E;cbn[fst snd]in*;rewrite E in D;injection D as<-;exact B. Qed.
Lemma Ykh3:List.Forall(@YNL F)Ykgm.
Proof.
unfold Ykgm.
repeat apply List.Forall_cons;[..|exact(Ykdj F)];(eapply known;[vm_compute;reflexivity|]).
- exact(Ykcb F). - exact(Ykcd F). - exact(Ykce F). - exact(Ykcg F). - exact(word_work F). - exact(YkQn F).
- exact(Ykfx F _ _ _ _ _ transaction_decl YkSi). - exact(records_work F). - exact(hashes_work F). - exact(grants_work F).
- exact(YkYD F). - exact(YkY8 F). - exact(YkYB F).
Qed.
Lemma empty_env:@Yds F(YaX Ykap).
Proof. exact Ykar. Qed.
Lemma Ykh4 m f o:@Yds F(YaX m) ->(forall ps p sh n,FLOOKUP Yi f=Some(ps,(p,sh)) ->o=Some n ->@Ycm F YI p n) ->
@Yds F(YaX(Ykgo m f o)).
Proof. intros E P;destruct o as[n|];[|exact E];refine(YIE m f n E _);intros ps p sh D;exact(P ps p sh n D eq_refl). Qed.
Lemma Ykh5:@Yds F(Ykgn Ykgm QEA.sharp_rows YkgC).
Proof. exact(Ykh0 _ _(Ykh2 _ Ykh3) (Ykh0 _ _(YkVH F)YkgL)). Qed.
Lemma Ykh6 names:@Yds F(YaX(Ykgp names Ykgm QEA.sharp_rows YkgC)).
Proof.
unfold Ykgp;refine(Yoz _(fun m=>@Yds F(YaX m))_ names Ykap empty_env).
intros m f E;refine(Ykh4 m f _ E _);intros ps p sh n D Q;exact(Ykh5 f ps p sh n D Q).
Qed.
Lemma Ykh7 sm m f:@Yds F(YaX sm) ->@Yds F(YaX m) ->@Yds F(YaX(Ykgr sm m f)).
Proof.
intros S E;refine(Ykh4 m f _ E _);intros ps p sh n D Q;unfold Ykgq in Q;rewrite D in Q.
refine(Ykh1 p _ _ n(fun x X=>S f ps p sh x D X)_ Q);intros x X.
refine(Ykh1 p _ _ x(fun y Y=>YaIb _ 2 E p y Y)_ X);intros y Y.
exact(Ykh1 p _ _ y(fun z Z=>YaKJ f ps p sh _ z E D Z) (fun z Z=>YkXn F m p z E Z)Y).
Qed.
Lemma Ykh8 sm names:@Yds F(YaX sm) ->@Yds F(YaX(Ykgs names sm)).
Proof. intro S;unfold Ykgs;exact(Yoz(Ykgr sm) (fun m=>@Yds F(YaX m)) (fun m f E=>Ykh7 sm m f S E)names Ykap empty_env). Qed.
Local Transparent Ykgu.
Lemma full_env:@Yds F(YaX Ykgu).
Proof. unfold Ykgu;exact(Ykh8 _ Ykgt(Ykh6 Ykgt)). Qed.
Local Opaque Ykgu.
Theorem Ykh9:List.Forall(@YNL F)Ykgx.
Proof.
pose proof full_env as E;pose proof Ykgz as K;unfold Ykgy in K;rewrite List.forallb_forall in K.
apply List.Forall_forall;intros[f n]In ps p sh D;specialize(K _ In);unfold Ykdf in K;cbn[fst snd]in K,D|- *.
destruct(YaX Ykgu f)as[k|]eqn:Q;[|discriminate K];apply N.eqb_eq in K;subst k;exact(E f ps p sh n D Q).
Qed.
End Fine.
 
Definition Yja(l:list(mlstring*N))f:option N:=match Ycq l f with Some n=>Some n|None=>Ycq Ykgx f end.
Definition YkhA(l:list(mlstring*N))f:=match Ycq l f with Some _=>l|None=>match FLOOKUP Yi f with None=>l|Some(_,(p,_))=>
if uses(Ycq l)p then match Ymv(Yja l)2 p with Some n=>(f,n)::l|None=>l end else l end end.
Definition YkhB l:=List.fold_left YkhA Ykgt l.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yi Ykgx Ymv uses Ykgt.
Lemma YHM l:List.Forall(YbV root start)l ->YiY root start(Yja l).
Proof.
intros G f ps p sh n D Q;unfold Yja in Q;destruct(Ycq l f)as[m|]eqn:R.
- injection Q as<-;unfold Ycq in R;destruct(List.find _ l)as[[g k]|]eqn:E;[|discriminate R];injection R as<-.
apply List.find_some in E as[In Eq];cbn[fst]in Eq;apply bool_decide_spec in Eq;subst g.
exact(proj1(List.Forall_forall _ _)G _ In ps p sh D).
- exact(Yfi root start p n(Ykh2 _ Ykh9 f ps p sh n D Q)).
Qed.
Lemma YkhC l f:List.Forall(YbV root start)l ->List.Forall(YbV root start) (YkhA l f).
Proof.
intro G;unfold YkhA;destruct(Ycq l f);[exact G|];destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(uses _ p);[|exact G];destruct(Ymv _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in*;rewrite D in D0;injection D0 as<- <- <-.
exact(YWv root start _ 2(YHM l G)p n Q).
Qed.
Theorem YkhD l:List.Forall(YbV root start)l ->List.Forall(YbV root start) (YkhB l).
Proof. intro G;unfold YkhB;exact(Yoz YkhA(List.Forall(YbV root start))YkhC Ykgt l G). Qed.
End Over.
End QdMh.

Module QdMi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAp QdLJ Qzh QdLK QdLk Qam QEA QdMh Qld.
 
Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl")))
(DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)]
(Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]])))
(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=3825909825783.
Definition log_loop_price:N:=16*10^21.
Definition push_specs:specs:=[(strlit "lst_push",Ygo push_price)].
Lemma YkhE:List.In(strlit "lst_push",push_price)Ykgx.
Proof. assert(H:List.existsb(fun a=>bool_decide(a=(strlit "lst_push",push_price)))Ykgx=true)by(vm_compute;reflexivity).
apply List.existsb_exists in H as(a&In&E);apply bool_decide_spec in E;subst a;exact In. Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[body sh]]|]eqn:D.
- refine(Yy1 _ _ ps body sh push_price D _);exact(proj1(List.Forall_forall _ _)Ykh9 _ YkhE ps body sh D).
- intros ps body sh D';congruence.
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;
unfold after,YiE,Yi7 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Ycm F YI log_loop log_loop_price.
Proof.
refine(Ytw F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(16*10^21)with 16000000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(Yfk(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+3825909827000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkXw _ 8 m eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkXv _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End QdMi.

Module Qyv.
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


Import Qa4 QaE QZt QfW Qaa Qlh.
Import list.
Import words.
Import option.
Import extra.
Import Lia.
Open Scope N_scope.
 
Section Raise.
Context {F:Type}.
Variable d:N.
Local Abbreviation S:=(state 64 F).
Definition raised(s:S):S:=set_clock(clock s+d)s.
Definition calm(p:prog 64)(s:S):Prop:=forall t,evaluate(p,s)=(Some TimeOut,t) ->False.
Lemma YkhF p s q u:calm p s ->child_run p s q u ->calm q u.
Proof.
intros C E t R;pose proof(Yirs _ _ _ _ _ E R)as X.
destruct(evaluate(p,s))as[r v]eqn:Z;cbn[fst]in X;subst r;exact(C v Z).
Qed.
Lemma YkhG root s q u:calm root s ->reached root s q u ->calm q u.
Proof. intros C R;induction R;[exact C|eapply YkhF;eauto]. Qed.
Lemma YXW p s r t:evaluate(p,s)=(r,t) ->r<>Some TimeOut ->evaluate(p,raised s)=(r,raised t).
Proof. intros R N;exact(evaluate_add_clock_eq p s r t d(conj R N)). Qed.
Lemma YkhH s e:eval(raised s)e=eval s e.
Proof. apply eval_upd_clock_eq. Qed.
Lemma YkhI s es:OPT_MMAP(eval(raised s))es=OPT_MMAP(eval s)es.
Proof. apply opt_mmap_eval_upd_clock_eq1. Qed.
Lemma YkhJ s:clock s<>0 ->dec_clock(raised s)=raised(dec_clock s).
Proof.
intro Z;unfold raised,dec_clock;destruct s;cbn in*;unfold set_clock;cbn;f_equal;lia.
Qed.
Lemma YkhK ls s:clock s<>0 ->set_locals ls(dec_clock(raised s))=raised(set_locals ls(dec_clock s)).
Proof. intro Z;rewrite(YkhJ s Z);reflexivity. Qed.
Lemma YkhL s f args b ls rt:QJ.entry_call s f args b ls rt ->QJ.entry_call(raised s)f args b ls rt.
Proof.
intros(vs&A&L&Z);exists vs;rewrite YkhI;split;[exact A|split;[exact L|]].
change(clock s+d<>0);lia.
Qed.
Lemma YkhM p s q u:child_run p s q u ->child_run p(raised s)q(raised u).
Proof.
intro E;destruct E.
- refine(dec_run x sh e p(raised s)val _ H0);now rewrite YkhH.
- constructor.
- constructor;exact(YXW _ _ _ _ H ltac:(discriminate)).
- constructor;now rewrite YkhH.
- pose proof H as(vs&_&_&Z);rewrite<-(YkhK ls s Z);econstructor;exact(YkhL _ _ _ _ _ _ H).
- pose proof H as(vs&_&_&Z);rewrite<-(YkhK ls s Z);econstructor;exact(YkhL _ _ _ _ _ _ H).
- rewrite<-(YkhJ s H1);econstructor;[rewrite YkhH;exact H|exact H0|change(clock s+d<>0);lia].
- eapply while_next_run;[rewrite YkhH;exact H|exact H0|change(clock s+d<>0);lia| |exact H3].
rewrite(YkhJ s H1);apply YXW;[exact H2|destruct H3;subst;discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key exn(set_locals(locals s)u)))with(set_var key exn(set_locals(locals(raised s))(raised u))).
eapply handler_run;[exact(YkhL _ _ _ _ _ _ H)| |exact H1|exact H2|exact H3].
rewrite(YkhK ls s Z);apply YXW;[exact H0|discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key val(set_locals(locals s)u)))with(set_var key val(set_locals(locals(raised s))(raised u))).
eapply continuation_run;[exact(YkhL _ _ _ _ _ _ H)| |exact H1|exact H2].
rewrite(YkhK ls s Z);apply YXW;[exact H0|discriminate].
Qed.
Theorem YMD root s q u:reached root s q u ->reached root(raised s)q(raised u).
Proof. intro R;induction R;[constructor|eapply reached_child;[eassumption|now apply YkhM]]. Qed.
End Raise.
Section Work.
Context {F:Type}.
Variables(charge:prog 64->N)(d:N).
Local Abbreviation up:=(@raised F d).
Lemma YkhN(low high:@subrun F)cap:
(forall p t,clock t<cap ->calm p t ->high p(up t)=low p t) ->
forall p s,clock s<=cap ->calm p s ->work_layer charge high p(up s)=work_layer charge low p s.
Proof.
intros Sub p;induction p;intros st Lim C;cbn[work_layer];try reflexivity;f_equal.
- rewrite YkhH;destruct(eval st e)as[v|]eqn:E;[|reflexivity].
destruct(bool_decide _)eqn:B;[|reflexivity];apply bool_decide_spec in B.
exact(IHp(set_var _ v st)Lim(YkhF _ _ _ _ C(dec_run _ _ _ _ _ _ E B))).
- destruct(evaluate(p1,st))as[r t]eqn:E.
assert(N:r<>Some TimeOut)by(intros ->;exact(YkhF _ _ _ _ C(seq_left_run _ _ _)_ E)).
rewrite(YXW d _ _ _ _ E N).
pose proof(IHp1 st Lim(YkhF _ _ _ _ C(seq_left_run _ _ _)))as L.
destruct r;[exact L|rewrite L;f_equal].
apply IHp2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact(YkhF _ _ _ _ C(seq_right_run _ _ _ _ E))].
- rewrite YkhH;destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
pose proof(YkhF _ _ _ _ C(branch_run _ _ _ _ _ E))as X.
destruct(negb _);[exact(IHp1 _ Lim X)|exact(IHp2 _ Lim X)].
- unfold Yao;rewrite YkhH.
destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
destruct(bool_decide(w=n2w 0))eqn:W;cbn[negb andb];[reflexivity|].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite E,W;cbn[negb];rewrite Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;cbn[negb];apply N.eqb_neq in Z.
assert(W0:w<>n2w 0)by(intro X;rewrite(proj2(bool_decide_spec _)X)in W;discriminate W).
rewrite(YkhJ d st Z).
pose proof(YkhF _ _ _ _ C(while_body_run _ _ _ _ E W0 Z))as Cb.
destruct(evaluate(p,dec_clock st))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YXW d _ _ _ _ R N);cbv beta iota zeta.
rewrite(IHp(dec_clock st)ltac:(change(clock st-1<=cap);lia)Cb);f_equal.
destruct(Yli r)eqn:K;[|reflexivity].
assert(Next:r=None \/r=Some Continue)by(destruct r as[[]|];try discriminate K;auto).
apply Sub;[pose proof(evaluate_clock _ _ _ _ R)as L;change(clock u<=clock st-1)in L;lia|].
exact(YkhF _ _ _ _ C(while_next_run _ _ _ _ _ _ E W0 Z R Next)).
- unfold Yih;rewrite YkhI.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(YkhK d ls st Z).
pose proof(YkhF _ _ _ _ C(called_run _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YXW d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct o as[[dst[[tag[key h]]|]]|];try reflexivity.
destruct(bool_decide(_=tag))eqn:T;[|reflexivity];apply bool_decide_spec in T;subst.
change(eshapes(up st))with(eshapes st);destruct(FLOOKUP(eshapes st)_)as[sh1|]eqn:Q;[|reflexivity].
change(is_valid_value(up st))with(is_valid_value st).
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1.
refine(Sub _ _ _(YkhF _ _ _ _ C(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En R Q V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
- unfold Yih;rewrite YkhI.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(YkhK d ls st Z).
pose proof(YkhF _ _ _ _ C(bound_run _ _ _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YXW d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1;apply bool_decide_spec in V2.
refine(Sub _ _ _(YkhF _ _ _ _ C(continuation_run _ _ _ _ _ _ _ _ _ _ _ En R V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
Qed.
Lemma YkhO m:forall m' p s,(m<=m')%nat ->(N.to_nat(clock s)<=m)%nat ->calm p s ->
YbL charge m' p(up s)=YbL charge m p s.
Proof.
induction m as[|m IH];intros m' p s Le Lim C.
- destruct m';cbn[YbL];apply(YkhN _ _ 0);try exact C;try lia;intros;lia.
- destruct m' as[|m'];[lia|];cbn[YbL];apply(YkhN _ _(N.of_nat(Datatypes.S m)));[|lia|exact C].
intros q t Lt Ct;apply IH;[lia|lia|exact Ct].
Qed.
Theorem YkhP p s:calm p s ->source_work charge p(up s)=source_work charge p s.
Proof.
intro C;unfold source_work;apply YkhO;[|lia|exact C].
change(clock(up s))with(clock s+d);lia.
Qed.
End Work.
 
Definition YjG(d:N)(s0:state 64 HostMemory)(k:N):Prop:=
exists res t,evaluate(QG.entry_call,set_clock k s0)=(res,t) /\res<>Some TimeOut/\d<=clock t.
Theorem YkhQ d(P Q:_ ->_ ->_ ->_ ->Prop):
covered_starts(fun input ctxt s0 k=>YjG d s0 k ->P input ctxt s0 k) ->
(forall input ctxt s0 k,calm QG.entry_call(set_clock k s0) ->P input ctxt s0(k+d) ->Q input ctxt s0 k) ->covered_starts Q.
Proof.
intros A Back input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
pose proof(Yiru _ _ Good)as N.
pose proof(YXW d _ _ _ _ Run N)as Run2.
apply Back.
- intros v V;rewrite V in Run;injection Run as<- _;exact(N eq_refl).
- refine(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0(k+d)res(raised d t)Decls D Run2 Good _).
exists res,(raised d t);split;[exact Run2|split;[exact N|]];change(d<=clock t+d);lia.
Qed.
Theorem YkhR d p n:
covered_starts(fun _ _ s0 k=>YjG d s0 k ->Yb2 QG.entry_call(set_clock k s0)p n) ->YjF p n.
Proof.
intro A;refine(YkhQ d _ _ A _).
intros input ctxt s0 k C B s r t w At M Run N W.
pose proof(YkhG _ _ _ _ C At)as Cs.
refine(B(raised d s)r(raised d t)w(YMD d _ _ _ _ At)M(YXW d _ _ _ _ Run N)N _).
rewrite(YkhP _ d p s Cs);exact W.
Qed.
Theorem YkhS d s0 k p s r t:YjG d s0 k ->reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->d<=clock t.
Proof.
intros(res&v&Run&_&Late)At R.
assert(X:clock(snd(evaluate(QG.entry_call,set_clock k s0)))<=clock(snd(evaluate(p,s)))).
{ clear R;induction At as[|q w a u Q IH E];[reflexivity|exact(N.le_trans _ _ _ IH(YD2 _ _ _ _ E))]. }
rewrite Run,R in X;cbn[snd]in X;lia.
Qed.
End Qyv.

Module QdMj.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qam Qbu Qao QR0 Qft QfO Qcs QbN Qgx Qbx Qbl.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qdx QaG Qac QaK Qax QzU QW5 QM2 QQD QLm QcGr QXr QVf QW3 Qel Qcb Qak QZG QBL Q0J QT6 QvF QaN Qka QcY Qcpo Qcpp Qcpq.

Import QEb Qcq4 Qcq0 QaU QOV QagK QcqE QcqK QcqF Qbw Qao QcqN QcqA Qds QacL QdP Qbh QacM QcqD Qcq9 QcqB QcqC Qcq8 Qa0 QOT QaV QcmP QcqQ QcqM.

 
Section Walk.
Variables(K:list mlstring)(mark:prog 64->bool)(allow:funname->bool)(leaf cut:prog 64->bool)(effect:funname->list(exp 64)->bool).
Context {F:Type}(root:prog 64)(start:state 64 F)(L:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis coded:code start=Yi.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Hypothesis same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->
reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Hypothesis cut_sites:forall p s,cut p=true ->reached root start p s ->L s ->forall q t,reached p s q t ->mark q=true ->Site q t.
Local Abbreviation Yj7J:=(Qcpd.Yj7J K leaf effect root start L same leaves effects).
Local Abbreviation Yj7H:=(Qcpd.Yj7H K L same).
Local Abbreviation Yj7F:=(Qcpd.Yj7F effect root start L effects).
Theorem YkhT p:walk K mark allow leaf cut effect(fun _ _=>false)p=true ->forall s q t,reached root start p s ->L s ->
reached p s q t ->mark q=true ->Site q t.
Proof.
induction p;intros Check st site fin Root Init At Mark;cbn[walk]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT mark allow closed _ _ _ _(YP _ _ coded _ _ Root)Safe At);congruence];
match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;
try exact(cut_sites _ st Stop Root Init site fin At Mark);
apply andb_true_iff in Check as(Off&Check);apply Bool.negb_true_iff in Off;try discriminate Check;
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence;
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path;pose proof(YP _ _ coded _ _ Root)as Cs;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;destruct Check as(Free&Body).
exact(IHp Body _ _ _ Path(Yj7H m val st Free Init)Tail Mark).
- destruct Check as((A&B) &Prefix);inversion Edge;subst.
+exact(IHp1 A _ _ _ Path Init Tail Mark).
+apply orb_true_iff in Prefix as[Bad|Keep].
{ pose proof(YaT mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence. }
exact(IHp2 B _ _ _ Path(Yj7J p1 Keep _ _(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _))Init ltac:(eassumption))Tail Mark).
- destruct Check as(A&B);inversion Edge;subst.
match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;
[exact(IHp1 A _ _ _ Path Init Tail Mark)|exact(IHp2 B _ _ _ Path Init Tail Mark)].
- destruct Check as((Body&Ord) &Keep).
clear x u Edge Tail Path Cs.
remember(clock st)as fuel eqn:Fuel;revert st Fuel Root Init At.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->Root Init At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence.
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
inversion Edge;subst.
+exact(IHp Body _ _ _ Path Here Tail Mark).
+match goal with B:evaluate(p,dec_clock st)=(?r,u),R:_ \/_|- _=>
pose proof(YfQ p Ord _ _ _ B)as Flow;
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl;
destruct R as[->| ->];[|contradiction Flow];
refine(IH(clock u)ltac:(lia)u eq_refl Path(Yj7J p Keep _ u _ Here B)Tail);
eapply reached_child;[exact Root|eapply while_body_run;eassumption]end.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
rewrite orb_false_r in Check.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq mark allow closed _ _ _ _ _ _ Cs E Check)as Bad;
pose proof(YaT mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence end.
- destruct Check as(((Allowed&Free) &Rest) &Effect);rewrite orb_false_r in Allowed;inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq mark allow closed _ _ _ _ _ _ Cs E Allowed)as Bad;
pose proof(YaT mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence end.
+apply orb_true_iff in Effect as[Bad|Eff].
{ pose proof(YaT mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence. }
match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return ?w),?z) |- _=>
refine(IHp Rest _ _ _ Path(Yj7H m w _ Free(Yj7F _ st m0 l _ _ _ w z Root Eff _ Init E B))Tail Mark);
split;reflexivity end.
Qed.
End Walk.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Scratch:Yb4 caller Yc8 Yc7 YG.
Hypothesis Query:forall s key ret t,reached Yb0 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKA O item bs arr tx msg(YyX bo rcs j).
Hypothesis Facts:Yj8w O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->
reached Yb0 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->
Ya(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.

Local Abbreviation credit_live:=(QcqN.credit_live O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation credit_address:=(QcqN.credit_address O bs bo log caller rcs j).
Local Abbreviation YjBC:=(QcqN.YjBC O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation YjBE:=(QcqN.YjBE O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation YjBD:=(QcqN.YjBD O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts Writers).
Theorem credit_sites:Pk caller ->
forall q u,reached Yb0 caller q u ->YjBA q=true ->credit_live u/\Yj8s q=true.
Proof.
intros P q u At0 Mark0.
destruct create_walk as(Closed&Walk).
refine(YkhT YWY YjBA late(fun _=>false)Yj8s YjBB
Yb0 caller credit_live(fun q u=>credit_live u/\Yj8s q=true)
(proj1(path_mapped _ _ _ _ M0 Root))Closed YjBC _ YjBD _ Yb0 Walk caller q u
(reached_root _ _)
(conj(Yj95 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(Yj99 caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p s Cut At Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[Yj8s]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya2 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq YjBA late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaT _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yi)Quiet Next);congruence. }

destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.

Lemma credit_memory:Pk caller ->
forall p args,YN p(strlit "create_ether")args ->
forall a,credit_address a ->forall u b ls rt r t,reached Yb0 caller p u ->
QJ.entry_call u(strlit "create_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->memory t a=memory u a.
Proof.
intros P p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:YjBA p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites P p u At Mark)as(Inv&Cut).
assert(Effect:YjBB(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with Yj8s(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true&&sender_args args=true)in Cut;cbn in Cut.
change(sender_args args&&true=true);rewrite Cut;reflexivity. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(YjBD p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(YjBE _ a After Addr)(eq_sym(YjBE _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed&Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(Yeq _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(YdVj _ _ Closed(b,set_locals ls(dec_clock u))Cu Good err t E).
Qed.

Theorem credit_frames out logs:Pk caller ->
(forall a,YjAl caller out logs a ->credit_address a) ->
YjB6 caller out logs/\
forall p args,YN p(strlit "create_ether")args ->
YcE Yb0 caller(field_word bo rcs)p(strlit "create_ether")args.
Proof.
intros P Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold YjAp in*;rewrite(credit_memory P p args Here a(Cells a In)u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_&_&_&_& (_&Steady) &_).
unfold field_word in*;rewrite(credit_memory P p args Here _(or_introl Steady)u b ls rt r t At Enter E Finish);exact Same.
Qed.

 
Theorem YkhU out logs hp:Pk caller ->
Ya caller(strlit "out")out ->Yj caller out 16=panSem.Word logs ->
Yo caller hp ->w2n out+96<=w2n hp<=w2n Yz ->
w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out ->
(forall a,YjAl caller out logs a ->credit_address a) ->YjAi caller out logs hp.
Proof.
intros P Out Slot H Fit Front Above Room Cells.
destruct(credit_frames out logs P Cells)as(Logs&_).
destruct Facts as(Bo&_).
assert(Apart:forall a,YjAl caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_&Off)|(Hi&_)].
- assert(W:YyX bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yq in Hi by(pose proof(w2n_lt hp);lia);lia. }
refine(YjB7 caller bo out logs hp(path_mapped _ _ _ _ M0 Root)Out Slot _ Bo Apart Logs).
exists hp;split;[exact H|lia].
Qed.
End Before.
 
Theorem YkhV {F}(s:state 64 F)out logs base:
mapped s ->logs<>n2w 0 ->YDK s logs(Yr6 YG base) ->YjAi s out logs base ->
forall en,reached Yb0 s(Yh guestFn_encode_receipt)en ->YjAh en.
Proof.
intros M Nz Data Carry en At.
destruct(YjAW s en M At)as(u&v&ls&rt&U&V&Enter&Eq).
destruct(Carry u U)as(Out&Slot&(hp&Hp&Low&Hi)&Keep).
destruct(YjAd u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
pose proof(YP _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")logs)by(rewrite Eq;exact(YjAX v logs ls rt Cv L Enter)).
assert(He:Yo en hp)by(unfold Yo;rewrite Eq;change(Yo v hp);unfold Yo;rewrite G;exact Hp).
assert(Ke:forall a,YjAe s logs a ->memory en a=memory s a).
{ intros a In;rewrite Eq;change(memory v a=memory s a);rewrite Mem;exact(Keep a In). }
destruct(YjAg s en logs _ _ hp Data Low Ke)as(Rows&_).
intros h Hh _.
assert(h=hp)by(unfold Yo in Hh,He;rewrite He in Hh;now injection Hh);subst h.
exists logs;exact(conj Le Rows).
Qed.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Section Closed.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Ya9 start ws.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
 
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma prefix_query s key ret t:reached Yb0 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
exact(Yj6n O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(Ends _ _ _ _(YdWr start caller s(evaluate_decls_functions _ guestAst s0 D)Root At)Ev)World Ps A K).
Qed.
Lemma prefix_held:YjBq O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in*.
assert(In0:reached Yb0 caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:Yzo start caller b en)
by(split;[exact In0|exact(Yn _ _ _ _ _ _ Root(Y6E _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(Y9j O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(Yj7j bs tx log msg fence first u ls key K)as Ke.
pose proof(Yj9S input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,Yzo start caller(Yh guestFn_get_account)s ->Pk s ->Ya s(strlit "addr")key0 ->Key s key0 ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
exact(Yj9R O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0
(Yj9S input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(Ends _ _ _ _(proj2 Ats)Es)). }
refine(Yj9C u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y2P u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(Yj9P O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(Y2P u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(Yj9Q O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem YkhW:del<>n2w 0 ->
forall en,reached Yb0 caller(Yh guestFn_encode_receipt)en ->YjAh en.
Proof.
intros Nz;destruct Storage as(Scr&_&Early0&_& (Out&_) &Pub).
destruct(Pub Nz)as(logs&hp&Slot&Nonzero&High&H&Fit&Data&Front&Above&Room&Cells).
refine(YkhV caller out logs hp(path_mapped _ _ _ _ M0 Root)Nonzero Data _).
exact(YkhU O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr prefix_query
be0 rcs skey fee j(YjBr O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0 prefix_held
out logs hp P Out Slot H Fit Front Above Room Cells).
Qed.
End Closed.
End Exit.
End QdMj.

Module QdMk.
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

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
 
Definition YkhX(start:S)lower:=forall site ls ret out,
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Yeu caller ->lower+13<=clock ret ->
exists bs pl rows n bo arr tx log buf msg fence first,
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\w2n tx<=w2n out/\
Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96).
Theorem YkhY input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjaB start(lower+1+1+1+1+1) ->
YkhX start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(YQx input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))
as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YOp input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaD _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLf start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaC _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YRy input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDm start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrd.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YEH input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGm input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm5.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
 
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjGn input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)
as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(YjZq input ctxt s0 k(lower+1)(lower+1+1+1)b en sc e bo arr pl rows n bs c raw stb rcs
D U P Sponge CodeBo BsBo CBs Mb Seed Rcs RawEnd ArrStb At Guard Entry Linked Hit Indexed ltac:(lia)Fee FeeLinks)
as(tx1&msg1&rd1&rn1&rc1&sd1&sn1&cap1&j1&Ts1&_&_&_&Bound&_&Away&_& ((_&Vr1&_) & (_&Vs1&_) &_)).
destruct(YjZp start en sc pub count M At Hit Pub Count)as(j&Index&Lt).
pose proof Facts as((Msg&_&_&_&_&Sk&Jl&_) &_&_& (Tabs&_&_&_&Warm&_) &_& (_&_&_& (Vr&_) & (Vs&_) &_) & (MsgP& (_&LogBo&BoArr&ArrTx&_) &_&SKO&_)).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in Sk;change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
rewrite Sk in Sk1;injection Sk1 as<-;rewrite Jl in J1;injection J1 as<-.
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
rewrite Ts in Ts1;injection Ts1 as<-.
set(V:=YiA raw rd rc stb sd scap)in*.
assert(Heap:exists hp:word 64,w2n rd+8*rc<=w2n hp/\w2n sd+8*scap<=w2n hp).
{ destruct Facts as(_&_&_&_&_& (_&_&_& (_&_&_&_&F1&_) & (_&_&_&_&F2&_) &_) &_);exists packet;exact(conj F1 F2). }
assert(Same:rd1=rd/\rc1=rc/\sd1=sd/\cap1=scap).
{ destruct Vr as(A1&_&A3);destruct Vr1 as(B1&_&B3);destruct Vs as(E1&_&E3);destruct Vs1 as(F1&_&F3).
rewrite A1 in B1;rewrite A3 in B3;rewrite E1 in F1;rewrite E3 in F3.
injection B1 as ->;injection F1 as ->;apply(f_equal(fun v=>match v with Word x=>w2n x end))in B3;apply(f_equal(fun v=>match v with Word x=>w2n x end))in F3;cbn beta iota in B3,F3.
destruct Heap as(hp&H1&H2);pose proof(w2n_lt hp);pose proof(w2n_lt tx).
pose proof(proj1(proj2(proj2(Bound rd1(8*rc1)ltac:(right;right;right;left;auto)))));pose proof(proj1(proj2(proj2(Bound sd1(8*cap1)ltac:(do 5 right;auto))))).
rewrite !w2n_n2w,!N.mod_small in B3 by lia;rewrite !w2n_n2w,!N.mod_small in F3 by lia;auto. }
destruct Same as(-> & -> & -> & ->).
assert(VB:forall b0 len,V b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n tx/\w2n bs+80<=w2n b0)by(intros b0 len I;apply Bound;right;right;exact I).
destruct(Position env Be)as(EnvBo&_&EnvLog);specialize(EnvLog log Jl).
assert(EnvTx:w2n(env+n2w 32)%w+24<=w2n tx)by lia.
 
destruct Admit2 as(e2&pl2&rows2&n2&bo2&arr2&tx2&log2&buf2&Route2&Ts2&J2&Ac)eqn:AdmitE;clear AdmitE.
rewrite Ts in Ts2;injection Ts2 as<-;rewrite Jl in J2;injection J2 as<-.
destruct(YiLj start sc e2 _ bs pl rows n bo arr tx log buf msg fence first _ pl2 rows2 n2 bo2 arr2 buf2 M Route2 Sponge Tabs
(proj1(proj1(proj2(proj2 Facts))))Warm Ac)as(world&item&Gaps&_&Live&JGap&_).
pose proof Cache as(hp&world0&item0&Hpc&_&Wc&_&Split).
assert(One:forall w q,YaC sc w q ->w=world0/\Yx q=Yx item0/\forall p i,YZ q p i ->YZ item0 p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Wc as(N1& (_&A1) &_&_&R1).
assert(h2=hp)by(unfold Yo in Hpc,Hh2;rewrite Hpc in Hh2;now injection Hh2);subst h2.
assert(w=world0)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item0)by(rewrite A1 in A2;now injection A2).
split;[reflexivity|split;[exact Addr|]].
rewrite(Ya7 sc hp hp q item0(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
assert(Low:forall w q,YaC sc w q ->forall p i,YZ q p i ->w2n p+i<=w2n bs \/w2n arr+128<=w2n p)
by(intros w q L p i Sg;destruct(Split p i(proj2(proj2(One w q L))p i Sg))as[B|(B&_)];auto).
assert(VClear:forall w q,YaC sc w q ->forall b0 len,V b0 len ->forall p i,YZ q p i ->YU b0 len p i).
{ intros w q L b0 len I p i Sg;destruct(Low w q L p i Sg)as[B|B].
- pose proof(VB b0 len I);unfold YU;lia.
- destruct L as(h&Hh&_&_&_&Wq);refine(Away h w q Hh Wq b0 len p i _ Sg B);right;right;exact I. }
assert(AtItem:forall w q,YaC sc w q ->forall p i,YZ q p i ->YZ item p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Live as(h&Hh&_&_&_&N1& (_&A1) &_&_&R1).
assert(h2=h)by(unfold Yo in Hh,Hh2;rewrite Hh in Hh2;now injection Hh2);subst h2.
assert(w=world)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item)by(rewrite A1 in A2;now injection A2).
rewrite(Ya7 sc h h q item(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
set(A:=fun(b0:word 64)(len:N)=>V b0 len \/(b0=log/\len=YJ) \/(b0=tx/\len=72)).
assert(Jb:16<=YJ)by(vm_compute;discriminate).
assert(Sp:88<=w2n YG)by(vm_compute;discriminate).
destruct(Clears bo arr pl rows n bs c en sc els ret packet tx msg A Places State At Hit Enter Body ltac:(lia)Ts Msg)as(fence2&first2&Exit&After).
{ intros b0 len[I|[(-> & ->)|(-> & ->)]];[pose proof(VB b0 len I);lia|lia|lia]. }
{ intros w q L b0 len[I|[(-> & ->)|(-> & ->)]]p i Sg;[exact(VClear w q L b0 len I p i Sg)|exact(JGap p i(AtItem w q L p i Sg))|exact(proj1(proj2(Gaps p i(AtItem w q L p i Sg))))]. }
assert(RcsArr:w2n rcs+16*j+24<=w2n arr)by lia.
assert(RcsRaw:w2n rcs+16*j+24<=w2n raw)by lia.
assert(VTx:forall b0 len,V b0 len ->w2n b0+len<=w2n tx)by(intros b0 len I;exact(proj1(proj2(proj2(VB b0 len I))))).
destruct(Yja8 input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j world item fence2 first2
D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Rc Enter Body ltac:(lia)Cont Facts Places Admit2 FeeLinks
Bo Be Index Cf FeeKey EnvBo EnvLog EnvTx PlHi RowLo RowHi KeyLo KeyLog1 ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx Live)as(fence1&first1&Packet& (Top&Own) &_).
- intros b0 len[(-> & ->)|[I|(-> & ->)]]p i Sg.
+destruct(Low _ _ Live p i Sg);unfold YU,Yc6;lia.
+exact(VClear _ _ Live b0 len I p i Sg).
+destruct(Low _ _ Live p i Sg);unfold YU;lia.
- exact Exit.
- exact After.
- exact(Results en sc els ret packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j
Places State At Hit Enter Body ltac:(lia)Facts Index ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx(fun w q L b0 len I=>proj2(After w q L)b0 len(or_introl I))).
- exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence1,first1;exact(conj Packet(conj Top Own)).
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.
Theorem YkhZ input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->forall lower,lower<=clock start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YkhX start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YzK input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjmc input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaB start(lower+1+1+1+1+1))
by exact(Yjmb input ctxt s0 k(lower+1)D(YjZd start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKH input ctxt s0 k(lower+1)D U P Seeds
(Yjt6 start _(Yjt7 input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjJv input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave
(Yk0W input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)
Places Rb Cat Raw Stb Rcs At Time))). }
exact(YkhY input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdMk.

Module QXb.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation listing:=(listed(Ykfn++Ykfl)).
Definition YyF:=Yh guestFn_htab_union_into.
Definition Ykha:=match YyF with Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YLn:=Yh guestFn_destroy_storage.
Definition Ykhb:=match YLn with Dec _ _ _ p=>p|_=>Skip end.
Definition destroy_rest:=match Ykhb with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YXc:=match destroy_rest with Seq _ p=>p|_=>Skip end.
Definition Ykhc:=match YXc with Dec _ _ _(Dec _ _ _(Dec _ _ _ p))=>p|_=>Skip end.
Definition Ykhd:=match Ykhc with Seq(While _ b)_=>b|_=>Skip end.
Definition Ykhe:=match Ykhc with Seq _ p=>p|_=>Skip end.
Definition union_step:N:=51638118288619.
Definition Ykhf:N:=59289937939914.
Definition YMd:N:=6337635180400.
Lemma union_step_checked:YdJ listing Ykha=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykhg:YdJ listing Ykhd=Some Ykhf.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykhh:YdJ listing Ykhe=Some YMd.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition Ykhi n:=8000000000000+(4+Ykhf)*n.
Lemma Ykhj(c:word 64)n:w2n c<=n ->n<2^63 ->YF6 c<=n.
Proof.
intros Le Small;unfold YF6,Ye5.
change(w2n(n2w 0:word 64))with 0;change(INT_MIN 64)with(2^63);change(dimword 64)with(2*2^63).
rewrite !N.mod_small by lia;lia.
Qed.
Lemma Ykhk {F}(s:state 64 F)k sh e p a:
(forall v,eval s e=Some v ->Qc9.YbL(set_var k v s)p a) ->
Qc9.YbL s(Dec k sh e p)((1+operand_steps e)+a).
Proof.
intros Body r t j E Good W;eapply YqP;[|exact E|exact Good|exact W].
intros v V u o h;exact(Body v V o u h).
Qed.
Lemma Ykhl {F} key sh f args tail a b(s:state 64 F):
mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qc9.YbL(set_locals ls(dec_clock s))body a) ->
(forall body ls rt v u,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
shape_of v=sh ->Qc9.YbL(set_var key v(set_locals(locals s)u))tail b) ->
Qc9.YbL s(DecCall key sh f args tail)(YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(call body ls ret Entry res u j R ok J)as body_bound end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _)eqn:G;[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry]=>
destruct(YaN YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;
assert(Shape:shape_of v=sh)by(apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence);
pose proof(cont body ls ret v u Entry R Shape o final z T good H)end.
injection W as<-;lia.
Qed.
Local Opaque YdJ.
Theorem counted_union_work {F}(s:state 64 F)src count n:
mapped s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykha).
assert(Exact:Qc9.YbL s YyF(union_counted(YF6 count))).
{ set(work:=YI loop+(YI loop+union_step)*YF6 count).
replace(union_counted(YF6 count))with(declaration_work YyF(1+(work+2)))
by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YF6 count+2)))=14+(4+union_step)*YF6 count);lia).
apply(YVP YyF s(1+(work+2)));intros cap A.
pose proof(YsZ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGU loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye6 F _ YLt(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaaj entry(strlit "i")(strlit "cap")Ykha count union_step eq_refl eq_refl eq_refl(@Ye6 F _ YLt _ _ union_step_checked)M);
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykhj count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
 
Definition Ykhm {F}(s:state 64 F)n(inner:word 64):=exists c,Yj s inner 24=panSem.Word c/\w2n c<=n.
Definition Ykhn {F}(s:state 64 F)n:=exists tx outer addr,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yj s tx 32=panSem.Word outer/\Ya s(strlit "addr")addr/\
Ysv s outer(Ykhm s n).
Theorem Ykho {F}(s:state 64 F)inner count n:
mapped s ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->
Yj s inner 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YXc(30+((4+Ykhf)*n+YMd)).
Proof.
intros M Name Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykhd).
set(work:=YI loop+(YI loop+Ykhf)*YF6 count).
pose proof(Ykhj count n Le Small)as V.
assert(Exact:Qc9.YbL s YXc(declaration_work YXc(1+(work+YMd)))).
{ apply(YVP YXc s(1+(work+YMd)));intros v In.
cbn[eval]in In;rewrite Name in In;injection In as<-.
intros cap A.
assert(T:Ya(set_var(strlit "inner")(ValWord inner)s)(strlit "inner")inner)by(unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YsZ _ _ _ _ _ _ T Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)(set_var(strlit "inner")(ValWord inner)s))).
apply(YGU loop Ykhe work YMd entry M);[|exact(@Ye6 F _ YLt _ _ Ykhh)].
apply(Yaaj entry(strlit "i")(strlit "cap")Ykhd count Ykhf eq_refl eq_refl eq_refl(@Ye6 F _ YLt _ _ Ykhg)M);
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
first[change(declaration_work YXc(1+(work+YMd)))with(2+(5+(2+(1+(4+(4+Ykhf)*YF6 count+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(3+(5+(2+(1+(4+(4+Ykhf)*YF6 count+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(4+(5+(2+(1+(4+(4+Ykhf)*YF6 count+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(5+(5+(2+(1+(4+(4+Ykhf)*YF6 count+YMd)))))in B|change(declaration_work YXc(1+(work+YMd)))with(6+(5+(2+(1+(4+(4+Ykhf)*YF6 count+YMd)))))in B].

pose proof(N.mul_le_mono_l _ _(4+Ykhf)V);lia.
Qed.
Definition destroy_guard:=match destroy_rest with Seq p _=>p|_=>Skip end.
Lemma Ykhp {F}(s u:state 64 F)inner:
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->evaluate(destroy_guard,s)=(None,u) ->u=s.
Proof.
intros Name Run;change destroy_guard with(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite Name in Run.
change((if negb(bool_decide((if word_cmp asm.Equal(n2w 1:word 64)(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(panLang.Return(Const(n2w 0)),s)else evaluate(Skip,s))=(None,u))in Run.
replace(word_cmp asm.Equal(n2w 1:word 64)(n2w 0))with false in Run by(vm_compute;reflexivity).
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0:>word 64))eq_refl)in Run;cbn[negb]in Run.
rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run;congruence.
Qed.
Lemma Ykhq {F}(s u:state 64 F):
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)<>(None,u).
Proof.
intros Name Run;change destroy_guard with(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite Name in Run;rewrite(evaluate_eqn(panLang.Return _))in Run;change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(None,u))in Run;discriminate Run.
Qed.
Definition get_price:N:=1255862677210.
Lemma Ykhr:listing(strlit "htab_get")=Some get_price.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykhs:YdJ listing destroy_guard=Some 7.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykht {F}(s u:state 64 F)n inner:Yl u=Yl s ->Ykhm s n inner ->Ykhm u n inner.
Proof.
intros E(c&G&Le);exists c;split;[|exact Le];unfold Yj.
replace(memory u)with(memory s)by(symmetry;exact(f_equal(@memory _ _)E));exact G.
Qed.
Theorem Ykhu {F}(s:state 64 F)n:
mapped s ->Ykhn s n ->n<2^63 ->Qc9.YbL s YLn(Ykhi n).
Proof.
intros M(tx&outer&addr&Ts&Slot&Addr&Values)Small.
set(scan:=30+((4+Ykhf)*n+YMd)).
assert(Exact:Qc9.YbL s YLn(5+(YI Ykhb+(get_price+(1+(7+scan)))))).
{ apply(Ykhk s(strlit "outer")One(Yba(strlit "ts")32)Ykhb);intros v V.
assert(v=ValWord outer)as ->.
{ cbn[Yba Yfn eval extra.OPT_MMAP]in V;rewrite Ts in V;change(mem_load One(tx+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in V.
rewrite(proj1 WORD_ADD_0)in V;cbn[mem_load mem_load_f]in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Slot;rewrite Slot in V;injection V as<-;reflexivity. }
set(en:=set_var(strlit "outer")(ValWord outer)s).
assert(O:Ya en(strlit "outer")outer)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya en(strlit "addr")addr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Entry:forall body ls rt,QJ.entry_call en(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]body ls rt ->
body=Yh guestFn_htab_get/\FLOOKUP ls(strlit "t")=Some(ValWord outer) /\FLOOKUP ls(strlit "key")=Some(ValWord addr)).
{ intros body ls rt(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite O,A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code en)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as<- <- <-;split;[reflexivity|split;reflexivity]. }
change Ykhb with(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_rest).
apply(Ykhl _ _ _ _ _ get_price(1+(7+scan))en M).
- intros body ls rt E;destruct(Entry body ls rt E)as(-> &_).
intros r t k Run Ok W;refine(YLt _ _ _ _ _ _ Ykhr(set_locals ls(dec_clock en))r t k M Run Ok W);vm_compute;reflexivity.
- intros body ls rt v u E Run Shape;destruct(Entry body ls rt E)as(-> &Lt&Lk).
set(st:=set_locals ls(dec_clock en))in*.
pose proof(Yyj st u v(proj1 M)Run)as Fr;change(Yl st)with(Yl s)in Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
set(af:=set_var(strlit "m")v(set_locals(locals en)u)).
assert(Name:FLOOKUP(locals af)(strlit "m")=Some v)by(unfold af;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change destroy_rest with(Seq destroy_guard YXc).
apply(YsB af destroy_guard YXc 7 scan).
+intros r t k Ru Ok W;exact(@Ye6 F _ YLt _ _ Ykhs af r t k Mu Ru Ok W).
+intros w Go;destruct(YLz st u v Run)as[Miss|(x&val&_&_&Hit)].
*exfalso;rewrite Miss in Name;exact(Ykhq af w Name Go).
*destruct(YH2 v Shape)as(flag&value&Pair);pose proof Hit as Both;rewrite Pair in Both;injection Both as _ Value;subst val.
assert(Found:evaluate(Yh guestFn_htab_get,st)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),u))by(rewrite<-Hit;exact Run).
destruct(Ykht s af n value Fr(YND st u outer addr value _(proj1 M)Lt Lk Values Found))as(c&G&Le).
rewrite Hit in Name;pose proof(Ykhp af w value Name Go)as ->.
exact(Ykho af value c n Mu Name G Le Small). }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B;unfold scan,Ykhi in*.
change(YI Ykhb)with 3 in B||(let x:=eval vm_compute in(YI Ykhb)in change(YI Ykhb)with x in B).
unfold get_price,YMd in B;lia.
Qed.
End QXb.

Module QdMl.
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


Import QdLP QXb Qll Qag8.
Definition Y8v:prog 64:=match bloom_log_row with
|Dec _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b
|_=>panLang.Skip end.
Definition Ykhv:=While(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y8v.


Lemma topic_round_budget F:@Ycm F YI Y8v 1000000.
Proof.
refine(Ytw F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Y8v in change Y8v with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
Theorem Ykhw {F}(s:state 64 F)nt:mapped s ->Ya s(strlit "nt")nt ->
Ya s(strlit "j")(n2w 0) ->w2n nt<=1048576 ->Qc9.YbL s Ykhv 1100000000000.
Proof.
intros M Nt J Le r t k E Good W.
pose proof(Yaaj s(strlit "j")(strlit "nt")Y8v nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YF6 nt)in B.
pose proof(Ykhj nt 1048576 Le ltac:(vm_compute;reflexivity));lia.
Qed.
End QdMl.

Module QdMm.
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


Import QdLP QXb Qll Qag8 QdMl QGz.
Definition Ykhx:=match bloom_log_row with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Definition Ykhy:=match bloom_log_row with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Ykhz:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "log");Const(n2w 16)]).
Definition next_row:prog 64:=Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]).
Definition Yki0:=Dec(strlit "nt")One Ykhz(Dec(strlit "j")One(Const(n2w 0))(Seq Ykhv next_row)).
Example whole_row:bloom_log_row=Dec(strlit "log")One Ykhx(Seq Ykhy Yki0).
Proof. reflexivity. Qed.
Lemma Yki1 F:@Ycm F YI Ykhy 1000000.
Proof.
refine(Ytw F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Ykhy in change Ykhy with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
Lemma next_row_price F:@Ycm F YI next_row 4.
Proof.
refine(Ytw F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];unfold next_row;open_step;gwalk;unfold after;lia.
Qed.
Definition Yki2 {F}(s:state 64 F):=forall v u n,eval s Ykhx=Some v ->
evaluate(Ykhy,set_var(strlit "log")v s)=(None,u) ->eval u Ykhz=Some n ->
exists nt,n=ValWord nt/\w2n nt<=1048576.
Theorem Yki3 {F}(s:state 64 F):mapped s ->Yki2 s ->
Qc9.YbL s bloom_log_row 1200000000000.
Proof.
intros M Count;rewrite whole_row.
set(k:=declaration_work Yki0(1+(1100000000000+4))).
assert(B:Qc9.YbL s(Dec(strlit "log")One Ykhx(Seq Ykhy Yki0))
(declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YVP;intros v V.
apply Yzh;[intros r t j;apply(Yki1 F);exact M|].
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
unfold k;apply YVP;intros n N z[= <-].
destruct(Count v u n V Run N)as(nt& -> &Small).
apply Yzh.
- apply(Ykhw _ nt);[exact Mu| | |exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdMm.

Module QdMn.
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


Import Qa2 QJ Qaw QagZ Qaga.


Import Qck Qax QQO Qcq7.
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Local Abbreviation bl:=(Yh guestFn_logs_bloom).
Definition Yki4(p:prog 64):bool:=match p with
|Seq(panLang.Call _ f[Var Local k;Const n])(Dec j _ _ _)=>bool_decide(f=strlit "memzero" /\ k=strlit "out" /\ n=n2w 256/\ j=strlit "n")
|_=>false end.
Definition Yki5(f:funname):=bool_decide(f=strlit "logs_bloom").
Definition Yki6(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yki5 f|_=>false end.
Definition Yki7 f:=receipt_callee f&&negb(bool_decide(f=strlit "encode_receipt")).
Example bloom_checks:
forallb(YqF Yki4 Yki5)(functions guestAst)=true/\
forallb(YaG(YhU Yki4(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU Yki4(fun _=>false))(fun _=>true)enc=true/\
forallb(YaG Yki6 Yki7)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yki7)(functions guestAst)=true/\
excludes_site(fun _=>false)Yki7 enc=true/\
List.filter Yki6(Qci.subs enc)=[YdWa].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yki8 {F}(s t:state 64 F):
code s=Yi ->reached enc s bl t ->
exists u ls rt,lreach enc s YdWa u/\
QJ.entry_call u(strlit "logs_bloom")[loc "logs";loc "bloom"]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct bloom_checks as(D&P&Top&T&Fm&H&Only).
destruct(Yf8 Yki4(fun _=>false)Yki5 D P enc s t bl C Top eq_refl At eq_refl)
as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Yki5 in N;apply bool_decide_spec in N;subst f.
assert(Mk:Yki6 p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YMG Yki6 Yki7 enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter Yki6(Qci.subs enc)))by(apply List.filter_In;split;[exact(Qci.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdMn.

Module QdMo.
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


Import Qa2 QJ Qaw QagZ Qaga.


Lemma Yki9 {F}(s en:state 64 F)key e tail n hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
lreach(DecCall key One(strlit "alloc")[e]tail)s YdWa en ->
exists b,mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
lreach tail b YdWa en/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w n))).
Proof.
intros M H Fit Small V E.
destruct(Qel.YmY _ _ _ _ _ _ _ _ E)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Body)];[discriminate Bad|].
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with lreach _ ?x _ _=>exists x end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body Gl))).
Qed.
Ltac no_bloom R:=exfalso;pose proof(Qci.lreach_sub _ _ _ _ R)as X;vm_compute in X;repeat destruct X as[X|X];discriminate X||contradiction.
Lemma YkiA {F}(s en:state 64 F)g y no:
lreach(Seq YdWa(YdWY g y no))s YdWa en ->s=en.
Proof.
intros R;destruct(Qel.lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|(m&_&Right)]];[discriminate Bad| |no_bloom Right].
destruct(Qel.lreach_first _ _ _ _ Left)as[(_&E)|(p&u&E&_)];[symmetry;exact E|inversion E].
Qed.
End QdMo.

Module QdMp.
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

Definition YRm {F}(s:state 64 F)hp out st pad front:=
mapped s/\Ya s(strlit "out")out/\Yo s hp/\ Yb4 s st pad front/\
w2n hp<=w2n Yz/\w2n out<=heapEnd/\w2n out+256<=w2n hp.
Theorem YkiB {F}(s:state 64 F)hp out st pad front data i n:
YRm s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
i<n ->Yj9f s data n ->Yr6 front out(Yvw s data i+n2w 16)%w ->
Yki2 s.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(Yj9k s data i v P I Read)as ->.
set(row:=Yvw s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:Qag8.bloom_inv s hp out st pad front a u).
{ refine(Qag8.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(Qag3.Y9K 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:Qcq3.bloom_inv s hp out st pad front a u).
{ refine(Qcq3.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (Qag3.Y9K 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qbz.Yaa(memory s)row 16);split;[|exact(proj1(Rows i Active))].
rewrite(Yj9l u row 16 z L Field);unfold Qbz.Yaa;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
End QdMp.

Module QdMq.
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


Import QdMp Qeg.
Lemma YkiC {F}(s t:state 64 F)hp out st pad front:
YRm s hp out st pad front ->evaluate(Qag8.bloom_log_row,s)=(None,t) ->
YRm t hp out st pad front/\ forall a,Yr6 front out a ->memory t a=memory s a.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)Run.
assert(High:forall a,w2n front<=w2n a ->w2n Yz<=w2n a ->
Qcq3.bloom_inv s hp out st pad front a t).
{ intros a A B.
assert(Safe:Qcq3.bloom_safe s hp out st pad front a Qag8.bloom_log_row).
{ unfold Qag8.bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply Qcq3.bloom_dec;[discriminate|]|apply Qcq3.bloom_seq|
apply Qcq3.bloom_while;[reflexivity|]|apply Qcq3.bloom_assign;discriminate|
apply Qcq3.bloom_add;[exact Hi|exact Cap|exact A|exact B|lia|vm_compute;reflexivity]]. }
exact(Safe s t(conj M(conj O(conj H(conj S eq_refl))))Run). }
assert(Low:forall a,w2n front<=w2n a ->w2n a+8<=w2n out ->
Qag8.bloom_inv s hp out st pad front a t).
{ intros a A B.
assert(Safe:Qag8.bloom_safe s hp out st pad front a Qag8.bloom_log_row).
{ unfold Qag8.bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply Qag8.bloom_dec;[discriminate|]|apply Qag8.bloom_seq|
apply Qag8.bloom_while;[reflexivity|]|apply Qag8.bloom_assign;discriminate|
apply Qag8.bloom_add;[exact Hi|exact Cap|exact A|lia|exact B|vm_compute;reflexivity]]. }
exact(Safe s t(conj M(conj O(conj H(conj S eq_refl))))Run). }
split.
- destruct(High(n2w(2^64-1))ltac:(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt front);change(dimword 64)with(2^64)in*;lia)
ltac:(vm_compute;discriminate))as(Mt&Ot&Ht&St&_).
exact(conj Mt(conj Ot(conj Ht(conj St(conj Hi(conj Cap Fit)))))).
- intros a(A& [B|B]);[exact(proj2(proj2(proj2(proj2(Low a A B)))))|exact(proj2(proj2(proj2(proj2(High a A B))))) ].
Qed.
End QdMq.

Module QdMr.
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
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
YRm s hp out st pad front/\ YDK s logs(Yr6 front out) /\
Ynd s logs=n/\ Ya s(strlit "p")(YoE s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma rows_work {F}(s:state 64 F)hp out st pad front logs n:
row_inv s hp out st pad front logs n n ->
Qc9.YbL s rows(YI rows+(YI rows+1200000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(Ynt YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row
(fun s fuel=>row_inv s hp out st pad front logs n fuel)1200000000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(Yekl x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yekj in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(Yki3(dec_clock x) (proj1 Setup)
(YkiB(dec_clock x)hp out st pad front(YoE x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L))))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YkiC(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
pose proof(proj1(Y1j x u logs _ Layout Keep))as LayoutU.
assert(Cn:Ynd u logs=Ynd x logs)by(unfold Ynd,Qbz.Yaa;rewrite Keep by exact C;reflexivity).
assert(Cp:YoE u logs=YoE x logs)by(unfold YoE,Qbz.Yaa;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybk(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybk(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhS(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
End QdMr.

Module QdMs.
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

Import QdMr QGz Qc9 QmH QxA QKP QdLA QdLP QhI.
Definition clear_bloom:=YFg(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Ycm F YI clear_bloom 1000000.
Proof.
refine(Ytw F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YFg,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YWb;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Ycm F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Ytw F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
YRm s hp out st pad front ->Ya s(strlit "logs")logs ->YDK s logs(Yr6 front out) ->
Qc9.YbL s(Yh guestFn_logs_bloom)5200000000000000000000.
Proof.
intros Setup Logs Data;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=5200000000000000000000-2000000).
assert(Q:Qc9.YbL s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzh;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YDK u logs(Yr6 front out)).
{ refine(proj1(Y1j s u _ _ Data _));intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
apply YVP;intros n Nv p Pv i[= <-].
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd u _ _(n2w 8)Lu)(Qbz.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd d _ _(n2w 0)Ld)(Qbz.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoE u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoE u logs))d)).
assert(Init:row_inv head hp out st pad front logs(Ynd u logs)(Ynd u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb4 u st pad front)by(unfold Yb4;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynd;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzh rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdMs.

Module QdMt.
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


Import Qa2 QJ Qaw QagZ Qaga.

Import QdMo QdMs QdMp Qc9.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qc9.YbL(set_locals ls(dec_clock en))p 5200000000000000000000.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YDK s logs(Yr6 front buf) ->
lreach(YdWb g yes no)s YdWa en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data R.
destruct(Yki9 s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)
as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkiA _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb4 en st pad front)by(unfold Yb4 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qc9.YbL ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _).
destruct(Y1j s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &_).
assert(Shift:forall a,Yr6 front buf a ->Yr6 front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3c in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QdMt.

Module QdMu.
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
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY.

Import Qcq4 Qagb Qcq0 Qcpu Qcpx Qcq5 QdMo QdMt Qa2.

Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
Ya s(strlit "logs")logs ->YDK s logs(Yr6 front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no)s YdWa t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qel.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qel.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjAD s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUK "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qel.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qel.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YYR(loc "cumulative_gas"),v)=(None,y))by(exact(YdWg _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEJ v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybk(strlit "start")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb4 y st pad front)by(unfold Yb4;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybk(strlit "logs")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Yr6 front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3c in Free;rewrite Area by lia;apply W;lia. }
destruct(Y1j s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY Scope).
Qed.
End QdMu.

Module QdMv.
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
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY Qagb Qbg QsP.

Import QT6 Qcq5 Qcq0 Qcpu Qcq4 Qcpx.

Import QdMo QdMt QdMu Qa2 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "logs")logs ->YDK s logs(Yr6 front hp) ->
lreach(Yh guestFn_encode_receipt)s YdWa t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qel.YmY _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1j s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(Yj9q entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdWi=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdWi;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(Yki9 b t(strlit "buf")YdWi _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb4 c st pad front)by(unfold Yb4 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybd _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybd _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdWj "succeeded")(YdWj "tx_type")YdWk YdWl)head YdWa t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Yr6 front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1j s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdMv.

Module QdMw.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.

Import QcqC QdMn QdMv QdMt.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:
mapped s ->YjA(Yks(w2n out+96))s ->YdW5 s out ->
reached Yb0 s(Yh guestFn_encode_receipt)en ->
YjAh en ->
forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->
Qc9.YbL t(Yh guestFn_logs_bloom)5200000000000000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdX7 s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdX6 s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yki8 en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdMw.

Module QdMx.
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

Import QAp Qzh.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiE(w2n(p-(d+n2w 9))%w)|_=>800 end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(YkRn F)|exact(Y9Q F)|exact(YkRt F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiE ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsC(w2n n)|_=>0 end)YOQ);(strlit "rlp_finish_list",priced finish_steps(fun _ _=>True))].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(YkRx F)|exact(finish_list_spec F)]. Qed.
Definition enc_price:N:=100000000000000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000000000000*i.
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,
l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=YcP+100/\b<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh YgZ str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body
ZIP map List.map fst snd List.app rev List.rev YkP2 YdzF priced returns Ygo pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with|- _/\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:YiE n<=1000000000000.
Proof. unfold YiE,Yi7;lia. Qed.
Lemma short_string n:YsC n<=1000000000000.
Proof. unfold YsC,Yi7;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with|- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with|- 800+YiE ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=
unfold after,enc_price,YcP in*;
repeat match goal with
|H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H
|H:?c<=YsC ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H
end;
repeat match goal with
|H:?c<=1100000000000|- _=>revert H
|H:?c<=1000000000000|- _=>revert H
end;
clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Ycm F YI(Yh guestFn_encode_logs)enc_price.
Proof.
refine(Ytw F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(YgO w(lg+n2w 0)%w) (YgO w(lg+n2w 8)%w);intros p n.
apply(Yfk(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i&q&In& -> &Pay);reduce;pose proof(Y7k _ _ In)as Top;unfold Yi7 in Top.
assert(Rest:a<=50000000000000000000000)by lia.
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in*;
try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsC,Yi7 in*;lia].
values.
match goal with|- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(YkPN T m p l w a kx kb kn kr eq_refl _)end.
match goal with|- context[Seq(While _ _) ?q] =>set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsC,Yi7 in*;lia].
change(w2n(n2w 20:word 64))with 20 in*.
cbn[YOQ]in H3.
destruct H3 as(L&_&_&Hi&Fit).
apply(Yfk(topics_state p n lg d i q(YgO u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(YgO w' (YgO u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,YcP in*;lia.
- unfold after,YsC in*;lia. }
intros l v b(j&t&old& -> &Small&Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,YcP in*;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,YcP,YsC,Yi7 in*;lia].
destruct v0 as[[x]|?|? ?];cbn[YOQ]in H6;try solve[tauto].
destruct H6 as(_&_&Lo&_&Safe).
change(w2n(n2w 32:word 64))with 32 in*.
enc_reduce;split;[apply Hx;unfold after,YcP,enc_price,YsC in*;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,YcP in*;lia).
unfold after,YsC in*;lia.
- unfold tail;enc_reduce.
abstract(repeat first[progress values|unknown|match goal with|- _/\ _=>split| |- forall _,_=>intro end];
try exact I;
try solve[apply Hx;tail_pay Cost Small Rest Pay];
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]];
tail_pay Cost Small Rest Pay).
Qed.
End QdMx.

Module QdMy.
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

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE.

Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition after_message(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition YkiD(p:prog 64):=match p with DecCall k _ f _ q=>bool_decide(k=strlit "out")&&bool_decide(f=strlit "process_message_call")&&after_message q|_=>false end.
Example after_message_sites:
forallb(YqF after_message(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhU after_message YkiD)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU after_message YkiD)(fun _=>true)QG.entry_call=true/\
after_message QG.entry_call=false/\after_message Yeu=true/\after_message YbfF=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yeu YbfF Ybf Yhe.
Lemma message_decl:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)).
Proof. exact output_wrapper_decl. Qed.
Theorem YkiE(start caller:S):mapped start ->reached QG.entry_call start Yeu caller ->
exists site ls ret out,reached QG.entry_call start YcS site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) /\
caller=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret).
Proof.
intros M At;destruct after_message_sites as(A&B&E&N&Y&Sysn).
destruct(Yf8 _ _ _ A B _ _ _ _(proj1 M)E N At Y)as(p&u&Rp&Edge& [Par|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Par.
cbn[YkiD]in Par;apply andb_true_iff in Par as(Par&Q);apply andb_true_iff in Par as(K&Fn).
apply bool_decide_spec in K;apply bool_decide_spec in Fn;subst.
match type of Rp with reached _ _ ?b _=>
assert(Hit:invokes_name(strlit "process_message_call")b=true)by(cbn[invokes_name];apply bool_decide_spec;reflexivity);
pose proof(Yc5(invokes_name(strlit "process_message_call"))QG.entry_call start u b(proj1 M)Rp Hit)as Found;
change(List.In b(YTH(strlit "process_message_call")))in Found end.
destruct route_callers as(_&_&_&_&_&Only&_);rewrite Only in Found.
destruct Found as[Sys|[Ord|[]]].
{ pose proof(eq_trans(eq_sym(f_equal YdKm Sys))YdKn)as T;cbn[YdKm]in T;subst;congruence. }
rewrite<-Ord in Rp;rewrite<-Ord in Edge;clear Ord Hit.
unfold YcS in Edge;inversion Edge;subst.
- exfalso;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>rename H into Enter end.
pose proof(Yb2W _ _ A u _ _ _ _ _(YP _ _(proj1 M)_ _ Rp)Enter Y)as Z;discriminate Z.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>rename H into Enter end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename H into Run end.
pose proof(YP _ _(proj1 M)_ _ Rp)as Cu.
destruct(Y2P u _ _ _ _ _ _ _ _ Cu Enter message_decl)as(Eb&_);subst.
assert(In0:reached QG.entry_call start Ybf _)by(eapply reached_child;[exact Rp|eapply bound_run;exact Enter]).
destruct(YAJ _ _ _(YP _ _(proj1 M)_ _ In0)Run)as(out& -> &_).
match type of Run with evaluate(_,set_locals ?ls _)=(_,?z)=>exists u,ls,z,out end.
split;[exact Rp|split;[|split;[exact Run|reflexivity]]].
match goal with H:shape_of _=_|- _=>idtac end.
exact Enter.
Qed.
 
Definition YkiF(caller:S)(good:word 64->Prop):Prop:=
exists out,Ya caller(strlit "out")out/\YjA(Yks(w2n out+96))caller/\YdW5 caller out/\
(good out ->forall en,reached Yb0 caller(Yh guestFn_encode_receipt)en ->YjAh en).




Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
 


End Facts.
End QdMy.

Module QdMz.
Import Qchq Qia Qao QU QN QaJ QaX QJ Qab Qf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgd Qah Qb5u QmT QbF QaF QQ QaL Qcu Qmq QCo Qoy Qb5q QcJ QiI Qpk QN Qad Qbp Qct Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qci8 QuL Qr0 Qir QMv Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Import alignment.
Import QciC Qcho QciD QcZB QciA QcUt Qxh Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh Qcld Qclf Qckx Qckw Qcks QcjN QvL QlD Qia Qj1 Qjf Qie Qcj7 QKw Qar QaA QbG QdC Qaz QY Qb3 QbY QCo Qct.
Import SourceSemantics.
Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae QciI QMf QciJ Qr0 QMv Qah Qir QciK Qcki QuL Qckr QIR Qn7 Ql7 Qac Qar QhH Q1S Qcks QN Qckv Qckw Qckm Qckt Qcku QdC Qcko Qckq Qgd QcI Qao QcR QcG0 QaU QcjC QcJZ.
Import extra.
Import Qgd QYQ.
Import asm.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Import lemmas.
Import QcM Ql7 Qjg QeW QaI QaR.
Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.
Import Qchj QFF Qauu.
Import list.
Import Qchk Qchl Qbj.
Import QavP QadL QadM QadK QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG Qaf Qag Qac Qaa.
Import QuL QavR QcGf Qar QT QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 QcJ QN Qaq Qad Qam QadN Qct Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj Qcho Qay QkU QUa Qg7 Qb8g QciD Qcht QzT QfT QcZ9 QiI QMA Qczk QaR QayZ QbR QbG QaA QiC Qci8 QvL Qae QvV Qckw Qckx Qclg Qczl QciE QV6 QdC QcyN QmS Qaj Qwy Qb4D Qd0 Qd2p Qd0S Qcc7 QcZS Qd7i QA9 Qcq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qgd Qar QT QbG QGX QaU QQ QcI Qab QdW Qao QJ Qckn QcJ QiI QN Qam QadN Qct.
Import alignment.
Import HostMemory.
Import Qcho QuL Qxs QdC QIR Qcko QcKv QfJ QcM QhH Q1S QrP QTm QCo Qckr QciI QA9 QkU Qni Qax Qbl QcG0 QHl Qcks Qckt Qckm.
Import QbQL QcI QJ Qaf QT QN QcR Qa3 Qg7 Q5p QaF Qak QaG QQ QG Qaa Qab Qbp Qad Qap Qae QavP Qbq QaU QZ QbI QtB Qdk ProtectedGlobal QU.
Import QNR Qbw Q75 QdP Qag Qac Qao QDT QbQN Qckk QbQM QY Qjd.
Import extra.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Import SourceSemantics.
Import Qcki QuL Qckl QcG3 Qai QaF QcR Qaj.

Import QGX QcZC Qckl Qckv Qckt Qckk QbQL Qckm Qd2N QcZ2 Qck QcP Qabs Qczr Qczq Qd0L Qd0M Qd0j Qd0k Qd0l Qd0m.

Import Qd0o QVA Q0f.

Import Qd0p QIO QbJj QaEz QbE QaT QaF3 QbPe QczO Qcm5 QczN QcG Qdx Qcs Ql3 Qcq QcyN QczP QczQ QczR QwD Qj5 QhF Ql7 Qb9 QcL QaH Qa5 Qio Qcj Qbb QaW Qbd QbN Qax QfO Qft QaS QcY QaI Qczg Qczh Qckx Qclg Qckg Qb5q Qb5u Qckw Qczj Qcho Qfn QcSJ Qxs Qd2K Qd2L.

Import Qcyw Qczl QciE QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj Q1t QxU QYY QOB QTU Qyh QiW QRs Qrq Qqv QyC Qce QAF QnP Qbw QvT Qf8 QP8 QqP QCu Qb7 QdD QSO QbR QbZ Qa3 Qks Qau QiC Qaj QfH Qdk Qe3 Qv7 Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QSa QzT QvV QI7 QIp QnK QeH Qh4 Qcf Qfc QMV QG QdQ Qbi QuR QMA Qd2W Qbz Qbs Qcl QcM Qoi QmL QlG Qa9 Qlr QxN Qpp QmW QUd QVO QdG QUa Q9M QZh QM4 QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln QkT QgI QRx Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC QcPj QcVA Q49 QmF QeC QLM QMP Qcy Qba QeE Qan QnX QoF QYs QdV Qas QYt Qczc Qcyv QcT8 QczX QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QTN QYW Q6R QT9 QnJ Qkx QlU QbC QaM QRr Qcm4 QczM Qczd Qczf Qczi Qczn QcyO Q77 Qcu4 QeW Qb5 Qt5 Qbv Qi1 Qczp QdF Qd0q QuY Qcsl QczS Qaur QbNU Qmt Qd0r Qd1h Qd20 Qd2Q Qd2P Qd2J Qd2N Qd2R Qd2L Qd0n Qd1m Qd2I Qd2S Qd2M Qd2F Qd2T Qd1g Qd2X Qd2E Qm7 QNS QCy Qd2V Qd2a Qcze Qd2Y Qd2b Qd2c Qd2r Qd2q Qd2s Qd2U Qchq.


Import QaJ QaX Qf4 Qb5u QmT QbF QaL Qcu Qmq Qoy Qb5q Qpk Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaf Qat QaE Qiv Qci8 Qci9 Qb8j Qh0 QIe QkK QSD QGX Qxs QdW QfT QcZ9 QcYp QcYq Qp7 Qb8g QiI Qam QadN QciC Qcho QciD QcZB QciA QcUt Qxh Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh Qcld Qclf Qckx QcjN QvL QlD Qia Qj1 Qjf Qie Qcj7 QKw QaA QbG Qaz Qb3 QbY.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae QciI QMf QciJ Qr0 QMv Qah Qir QciK Qcki QuL Qckr QIR Qn7 Ql7 Qac Qar QhH Q1S Qcks QN Qckv Qckw Qckm Qckt Qcku QdC Qcko Qckq QcI Qao QcR QcG0 QaU QcjC QcJZ Qgd QYQ.
Import asm.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Import lemmas.
Import QcM Ql7 Qjg QeW QaI QaR.
Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.
Import Qchj QFF Qauu.
Import list.
Import Qchk Qchl Qbj.
Import QavP QadL QadM QadK QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG Qaf Qag Qac Qaa.
Import QuL QavR QcGf Qar QT QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 QcJ QN Qaq Qad Qam QadN Qct Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj Qcho Qay QkU QUa Qg7 Qb8g QciD Qcht QzT QfT QcZ9 QiI QMA Qczk QaR QayZ QbR QbG QaA QiC Qci8 QvL Qae QvV Qckw Qckx Qclg Qczl QciE Qd2p QV6 QdC QcyN Qd2t Qd2S QuY QxV Qln.
Import SourceSemantics.
Import Qae Qmo Qay QaZ Qav QkH QPk Qwl QZm QLK QYb Qb0 QmY QbE QdY Qa4 QDh Qdl QmP QaN Qea Qbx QDl Qud QJb QJU QaT Qax QOG Qah1 QaS Q7l Qbk QcG Qdx QcY Ql3 Qcq Qw5 QmI Qpp Qao QvI Qat QaE Qaw Qcs QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh QiW QZ QcR QRs Qrq Qqv QyC Qce Qam QAF QnP Qbw QvT Qf8 QP8 QqP QCu.


Import Qb7 QdD QSO QbR QY QT QbZ Qa3 Qks QU Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ Qac Qag QSa QzT QvV QI7 QcJ QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QlB QcQr QcP4 Qln QxV QcUq QwU QcVi QcUk QaH Qcpx QMv QMA QUd QVO QaU QdG QUa Qaq Qap.

Import Q9M QZh QM4 QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt Qcyv QczS QcT8 QczX QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr Qcm4 QczM Qczd Qcze Qczf Qczi Qczn QcyO Q77 QiI QcJZ QuL QaV Qgd Qcu4 QeW Qb5 Qt5 Qbv Qi1 Qczp Qn7 QdC Qah QdF Qmb QdBo Qczo Qb6 QcqB Qcpu Qcps Qbz Qn6 QmW Qauu Qaur Qd6m Qczc QdAq Qd7i QdAh QdAr QdAs QdBn QdBp QdBq Qf0 QdAt QmS QcM Qcq0 Qcq4 QCW QdBx QbQQ Qd2W QdBy Qd2q Qd2r Qd2t Qd2b QdC2 QdBr QdBs QdBv QdBw QdBu Qda QdN Qwy.

Import QdC6 QdCC Qd1g Qd1m QdCD QdCE QrP QdCH QdCF Qb4D QbQw QbpB Qpk Qd7k Qd7j QdCL QdCM QaQ QcO QdAD QdCN QdCk QdD0 QvD Qd6u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;
first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdD1.
Local Example body_message_site:prefix_target(Yn0(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjk).
Proof. vm_compute;reflexivity. Qed.
Definition YkiG(start:S)cut:=
forall site els msg packet c frame last,
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf els One ->
Ya(set_locals els(dec_clock site))(strlit "msg")msg ->Yo site packet ->
reached Ybf(set_locals els(dec_clock site))creation_body c ->Ya c(strlit "msg")msg ->
evaluate(creation_body,c)=(Some(panSem.Return(ValWord frame)),last) ->cut<=clock last ->
Yj last packet 16=Yj c packet 16.
Theorem YkiH input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yb1 start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->
YkiG start(lower+1+1+1+1).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits site els msg packet c child last Rsc Enter Me Top AtC Mc Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybf(set_locals els(dec_clock site)))by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(Yn _ _ _ _ _ _ At0 AtC)as Rc.
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
assert(Timed:forall p a r z,reached creation_body c p a ->evaluate(p,a)=(r,z) ->clock last<=clock z).
{ intros p a r z V E;pose proof(YaO _ _ _ _ V)as T;rewrite Run,E in T;exact T. }
destruct(YgF _ _ _ _ body_message_site creation_body c c last _(reached_root _ _)Run)as(w&end_&Path&At&Slots&Eval).
destruct(YjO _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
change(reached creation_body c Ye1 w)in At.
destruct(YQ1 _ _ _ _ _ creation_body c w end_ _ At Eval)as(vs&q&lw&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ Mpc At)as Ms.
pose proof(Yai w _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(YZU _ _ _ _ _ _ _ _ Eval)as Tick.
assert(EnterW:QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ych lw rt)by(exists vs;repeat split;try assumption;lia).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Mc).
assert(Men:Ya(set_locals lw(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Mw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Timed _ _ _ _ InTail Tail)as TimeT.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals w)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mw. }
pose proof(Yn _ _ _ _ _ _ Rc InTail)as Ren.
assert(FrL:Yl last=Yl last_)by(rewrite Close,End;reflexivity).
 
pose proof(Yn _ _ _ _ _ _ Rc At)as Rw.
pose proof(YbK Ye1 w Ye1 w _ _ Ych lw rt(reached_root _ _)ltac:(split;reflexivity)EnterW)as WP.
change(reached Ye1 w Ych(set_locals lw(dec_clock w)))in WP.
pose proof(Yn _ _ _ _ _ _ Rw WP)as Rp0.
destruct(YjLD _ mid msg fr(YP _ _(proj1 M)_ _ Rp0)Men Child)
as(o&ls&rt1&ch&t&fin&OpenAt&Mo&Mso&Ent&Open&EP&TailP&FrEnd& ->).
set(p:=set_var(strlit "child")(ValWord fr)(set_locals(locals o)t))in*.
pose proof(Yn _ _ _ _ _ _ Rp0 OpenAt)as Ro.
pose proof(Yn _ _ _ _ _ _ Rp0 EP)as Rp.
pose proof(YaO _ _ _ _ EP)as Tr.
rewrite Child,TailP in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ TailP)as Tl.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt1 fr msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open eq_refl Mso Mw Men Mo WP EP Rw)
as(sc&c1&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&pk&stop&base&wide&
_&_&_&Rc1&Path1&Entry&Inc&OpenS&_&_&_&WarmP&ReadsP).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ AtC(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ WP EP))))as Tsite.
change(clock p<=clock site-1)in Tsite.
assert(pk=packet).
{ destruct(YjMV start site p(lower+1)Yax msg pk els M Base U P Rsc ltac:(lia)Enter Me(proj1 OpenS))as(H&_).
unfold Yo in H,Top;rewrite Top in H;now injection H. }
subst pk.
pose proof(YjON _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
pose proof OpenS as(_&NamesP& (Layout&_&_&Links&_) & ((Own0&_) &_) &_).
assert(c1=c).
{ pose proof Entry as(_&_&_&_&_&_&_&Src&_).
destruct(YjMV start site c1(lower+1)creation_body msg packet els M Base U P Rsc ltac:(lia)Enter Me Src)as(_&Down).
exact(YjmW _ c1 c(YP _ _(proj1 M)_ _ At0)Down AtC). }
subst c1.
pose proof Orders as(Nib&SpPl&PlBs&Cover&Geo&_&KeyLog&Room&Span&_&_&_&_&_&Lim).
set(e0:=set_locals lw(dec_clock w))in*.
set(a:=(packet+n2w 16)%w).
assert(Off:w2n a=w2n packet+16)by(apply Yq;pose proof(w2n_lt stop);lia).
assert(Cell:YB packet 40 a)by(split;lia).
 
assert(W1:memory e0 a=memory c a).
{ pose proof Entry as(_&_&_&CoverB&_&BsKey&_&Src&_&_&_&Seed&Ln&_&_&_&Reg&_).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorB).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ WP EP))as Tw.
refine(YjkD input ctxt s0 k(lower+1)c w e0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)CoverB Geo Src Rc Room Mc Seed Ln Path1 ltac:(lia)eq_refl Reg a _).
split;lia. }
assert(W2:memory p a=memory e0 a).
{ assert(U1:YD QG.entry_call start(lower+1+1))by(intros pp x f args b ls0 sh Pair R Here En Cu Aren;exact(U pp x f args b ls0 sh Pair R Here En ltac:(lia)Aren)).
assert(P1:YC QG.entry_call start(lower+1+1))by(intros tag x sp0 fp0 R Cu;exact(P tag x sp0 fp0 R ltac:(lia))).
change(w2n Yz)with scratchStart in Lim.
destruct(YXI input ctxt s0 k o ls rt1 t fr(lower+1)D U1 P1 Ro Ent Open ltac:(change(clock p)with(clock t)in*;lia)msg Mso ltac:(lia))as(_&HeapT).
change(memory t a=memory e0 a);rewrite HeapT by lia;exact(f_equal(fun m=>m a)(f_equal fst Mo:memory o=memory e0)). }
destruct(YjmY input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr
D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP TailP ltac:(lia))as(RowsF&W3).
destruct(YjOy input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr(fun _ _=>False)
D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP
ltac:(intros ? ? [])ltac:(intros ? ? ? ? ? [])TailP ltac:(lia))as(Held&_).
assert(Fmid:Yl en=Yl fin)by(etransitivity;[|exact FrEnd];reflexivity).
assert(NamesC:Ybt c log)by(pose proof Entry as(_&_&_&_&_&_&_&_&_&_&_& (_&Nm&_) &_);exact Nm).
unfold Yj;fold a.
rewrite(creation_packet_exit input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide c w mid last fr _ a
D U P Cover Room Span Geo Nib SpPl ltac:(lia)KeyLog NamesC Rc Mc Run ltac:(lia)InTail
(proj1(held_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(fun _=>False)fin fin en Fmid
(conj Held(fun q(F:False)=>match F with end))))
(YjmR _ _ _ _ _ _ _ _ _ _ _ fin en Fmid RowsF)Cell).
transitivity(memory en a);[reflexivity|]. now rewrite(f_equal(@memory _ _)Fmid:memory en=memory fin),(W3 a Cell),W2,W1.
Qed.
End QdMz.

Module QdN0.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import lemmas.
Import QmI Qi1 Qdi Qhu Qe6 QuJ.
Import finite_map.
Import extra.
Import Qbv QEg QuJ QmW Qi1 QdN QmI QrA QAW QYe Qi2 Qfk QaY QaN QaB Qfu Qam Qbi Qad Qbp QbR QjP QaV QaL QcK QPA QY QQb QU Qab QZ Qav Qae QQ QG QN QT QJ Qaf Qaa Qac Qauq Qts Qah.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import QaA QaB QfJ Qbp5 Qar QY QT Qa3 QU Qcc Qbf Qe0 Qau QbG Qbe Qaj QaM QbB Qa4 QQ Qi1 QcI QaL QmW Qbv Qab Qai Qav3 QFF QbD Qaf QbnM QJ QaV QJ7 Qpx Qac Qfy QeW Qcs3 QcSh QgB Qfc Qaa QaR QN Qaq Qas QG Qaz Qxz QbO Qbp QVA Qauu Qaur Qbpw QaS QcM QagW.
Import alist.
Import option.

Import Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL Qcpu Qad Qa1 QcX QT6 Qcq0 Qcq4 Qcpx Qcps Qf0 Qap Qy0 Qd7g QfN QHg QaR Qd7h QcqB QAw QVT QRq QaH QdM Qyy QaS Qae QnZ Qkm Qqm QrA Qbpw Qcs4 Qauu Qaur Qan Qa5o Qdt Qm2 Qak QY Qd7i QdAq QCW Qfc QNE Qfa QaWQ QcI Qauq Qdn Qag QbD Qdu QlR.
Import panLang.
Import panSem panProps.
Import Qcze QdAq Qd7i QdAr QdAs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdBq.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;
first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].

 
Lemma YkiI {F}(s t en mid post last:state 64 F)(msg packet stop frame:word 64)O:
mapped s ->reached Ybf s YkP post ->Yl post=Yl mid ->
Ya post(strlit "out")packet ->Ya post(strlit "frame")frame ->
evaluate(YkP,post)=(Some(panSem.Return(ValWord packet)),last) ->Yl t=Yl last ->
w2n msg+176<=w2n packet ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->w2n YG<=w2n msg ->
(forall i,i<12 ->memory en(packet+n2w(8*i))%w=Word(n2w 0)) ->
Yjeb en mid packet stop frame O ->Yj mid packet 16=Yj en packet 16 ->
Yj t packet 24=Word(n2w 0) ->Yj t packet 16=Word(n2w 0).
Proof.
intros M ResultAt Post Out Named Result Final Room Layout Span96 Front Zero(Record&_&Facts)Kept Pub.
pose proof(table_heap_span _ _ _ _ Layout)as Span.
pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(w2n Yz)with 2952790016 in Span;change scratchStart with 2952790016 in Lo.
assert(Small:forall b i,w2n b+i<18446744073709551616 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i I;apply Yq;exact I).
assert(Apart:YjeN frame packet).
{ intros i j I J Eq;apply(f_equal w2n)in Eq.
rewrite !Small in Eq by(destruct I as[<-|[<-|[<-|[]]]];lia).
destruct I as[<-|[<-|[<-|[]]]];lia. }
pose proof(path_mapped _ _ _ _ M ResultAt)as Mp.
pose proof(YjeS post last packet frame _(proj1 Mp)Out Named Apart Result)as Fields.
assert(Pm:memory post=memory mid)by exact(f_equal(@memory _ _)Post).
assert(Tm:memory t=memory last)by exact(f_equal(@memory _ _)Final).
unfold YjeO,Yj in Fields;rewrite Pm,<-Tm in Fields;fold(Yj mid frame 160)(Yj t packet 16)(Yj t packet 24)
(Yj mid frame 88)(Yj mid frame 136)(Yj mid packet 16)(Yj mid packet 24)in Fields.
destruct Fields as[(Quiet&_&Del)|(Same&_)].
- exfalso;destruct(Facts Quiet)as(hp&_& (tab&Slot&Table) &_).
destruct Table as(k1&k2&k3&k4&k5&k6&k7&_&_&_&_&_&_&_&_&_&_&_&_&_&Hold&_).
rewrite Slot,Pub in Del;apply(f_equal(fun v=>match v with panSem.Word x=>x end))in Del;cbv beta iota in Del.
destruct(Hold 0 ltac:(lia))as(H0&_);rewrite<-Del in H0.
vm_compute in H0;exact(H0 eq_refl).
- rewrite Same,Kept;exact(Zero 2 ltac:(lia)).
Qed.
End QdN0.

Module QdN1.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import lemmas.
Import QmI Qi1 Qdi Qhu Qe6 QuJ.
Import finite_map.
Import extra.
Import Qbv QEg QuJ QmW Qi1 QdN QmI QrA QAW QYe Qi2 Qfk QaY QaN QaB Qfu Qam Qbi Qad Qbp QbR QjP QaV QaL QcK QPA QY QQb QU Qab QZ Qav Qae QQ QG QN QT QJ Qaf Qaa Qac Qauq Qts Qah.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import QaA QaB QfJ Qbp5 Qar QY QT Qa3 QU Qcc Qbf Qe0 Qau QbG Qbe Qaj QaM QbB Qa4 QQ Qi1 QcI QaL QmW Qbv Qab Qai Qav3 QFF QbD Qaf QbnM QJ QaV QJ7 Qpx Qac Qfy QeW Qcs3 QcSh QgB Qfc Qaa QaR QN Qaq Qas QG Qaz Qxz QbO Qbp QVA Qauu Qaur Qbpw QaS QcM QagW.
Import alist.
Import option.

Import Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL Qcpu Qad Qa1 QcX QT6 Qcq0 Qcq4 Qcpx Qcps Qf0 Qap Qy0 Qd7g QfN QHg QaR Qd7h QcqB QAw QVT QRq QaH QdM Qyy QaS Qae QnZ Qkm Qqm QrA Qbpw Qcs4 Qauu Qaur Qan Qa5o Qdt Qm2 Qak QY Qd7i QdAq QCW Qfc QNE Qfa QaWQ QcI Qauq Qdn Qag QbD Qdu QlR.
Import panLang.
Import panSem panProps.
Import Qcze QdAq Qd7i QdAr QdAs Qb3o QD9 Qzr QPA QcG3 Qab QsP QaD QbF Qo9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBx.
Lemma YkiJ {F}(s t:state 64 F)base ret:
Ya s(strlit "out")base ->Ybh s ->w2n base+96<=dimword 64 ->
evaluate(YsT,s)=(Some(panSem.Return ret),t) ->Yj t base 16=Yj s base 16.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YVI ->scalar_field[]e).
{ intros d e H;cbn[YVI List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRg _ _ _ _ _ Out Empty Flds Run)as(_&Keep).
apply Keep;intros d e D Eq.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YVI List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as<- <-;auto. }
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem YkiK {F}(s t:state 64 F)msg packet:
code s=Yi ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word(n2w 0) ->Yo s packet ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route stop ls rt dep v,
reached Ybf s YdI route/\reached YdI route create_branch route/\
Ya route(strlit "msg")msg/\Ya route(strlit "out")packet/\
w2n msg+176<=w2n packet/\table_heap_frame s route packet stop/\w2n packet+96<=w2n stop/\
(forall i,i<12 ->memory route(packet+n2w(8*i))%w=Word(n2w 0)) /\
QJ.entry_call route(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt/\
evaluate(Yh guestFn_account_deployable,set_locals ls(dec_clock route))=(Some(panSem.Return v),dep) /\clock t<=clock dep/\
((Ybh dep ->Yj t packet 16=Yj dep packet 16) \/creation_result route t dep msg packet).
Proof.
intros C Msg Region Cell Top Run.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)
as(route&last&Path&Visit&Slots&E).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg _ C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQC(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
pose proof(Yero route last msg _ Arg Read E)as Guard.
pose proof(YP _ _ C _ _ Visit)as Cr.
destruct(YjO _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
assert(Ticks:clock t<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,E in T;exact T).
destruct Region as(hp&fp&sp&Arena&Ordered&Room0).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H,Top;rewrite Top in H;now injection H. }
subst hp.
destruct(YLG s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
pose proof(YjeZ s route YdI packet fp sp C Arena Ordered Steps)as Zero.
set(stop:=Yab packet(n2w 96))in*.
pose proof(proj1 Ptrs:Yo route stop)as TopR.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
exact(YAO key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbD _ _ _ _ Visit).
- exact(QQb.reached_byte_order _ _ _ _ Visit). }
assert(Room96:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
pose proof E as E0;rewrite(proj2 YqO)in E.
set(sel:=If YK3 create_branch YJt)in*.
assert(Route:evaluate(sel,route)=evaluate(create_branch,route)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel YkP,route)=(Some(panSem.Return(ValWord packet)),last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
assert(Left:reached YdI route create_branch route).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ Guard). }
destruct(evaluate(create_branch,route))as[r post]eqn:Make.
assert(Good:finishes r).
{ destruct r as[r|];[|now left].
destruct(evaluate(create_branch,route))as[r0 p0]eqn:X in Make;injection Make as -> ->.
injection E as ->_;right;exists(ValWord packet);reflexivity. }
destruct(YjjM route post r Cr Make Good)as(ls&rt&dep&v&u&Enter&Body&Sh1&Sh2&Tail& ->).
set(after:=set_var(strlit "dep")v(set_locals(locals route)dep))in*.
assert(Ea:reached create_branch route(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
assert(Td:clock t<=clock dep).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Visit(Yn _ _ _ _ _ _ Left Ea)))as T;rewrite Run,Body in T;exact T. }
assert(OutA:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(MsgA:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg).
exists route,stop,ls,rt,dep,v.
refine(conj Visit(conj Left(conj Arg(conj Out(conj Room0(conj Layout(conj Span(conj Zero(conj Enter(conj Body(conj Td _))))))))))).
destruct(YjjO after u r Tail Good)as[(w& -> &Stores)|(-> &Step&Call)].
- left;intro Empty;injection E as -> <-.
transitivity(Yj u packet 16);[exact(f_equal(fun m=>m(packet+n2w 16)%w)(f_equal(@memory _ _)Final))|].
exact(YkiJ after u packet _ OutA Empty Room96 Stores).
- right;cbn iota in E.
set(post:=YcQ route u(strlit "dep"))in*.
destruct(YbCs post last _ E)as(o&frame&Wo&Fr).
destruct(Yq6 _ _ _ _ _ Call)as(vals&p&binds&sh&ret&m&A&L&Exec& ->).
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)Cr)).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Ca D L)as ->.
assert(Value:ret=ValWord frame).
{ unfold post,Ya,YcQ in Fr;cbn[set_locals locals]in Fr;rewrite FLOOKUP_pan_res_var_thm in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;injection Fr as ->;reflexivity. }
subst ret.
assert(Mc:Ya(set_locals binds(dec_clock after))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in MsgA;rewrite MsgA in A;injection A as<-.
unfold lookup_code in L;rewrite Ca,D in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as LocalShape _;rewrite<-LocalShape;reflexivity. }
exists(set_locals binds(dec_clock after)),m,frame,post,last.
split.
{ eapply Yn;[exact Left|].
rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact Body|exact Sh1|exact Sh2]]|exact Step]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YEB _ _ _ _ _ Call). }
split;[reflexivity|split;[exact Mc|split;[exact Exec|]]].
split.
{ rewrite(proj2 YqO);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel YkP route post Route). }
split;[reflexivity|split;[|exact(conj Fr(conj E(conj Final Ticks)))]].
unfold post;apply YcJ;[discriminate|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact OutA.
Qed.
End QdN1.

Module QdN2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qgd Qar QT QbG QGX QaU QQ QcI Qab QdW Qao QJ Qckn QcJ QiI QN Qam QadN Qct.
Import alignment.
Import HostMemory.
Import Qcho QuL Qxs QdC QIR Qcko QcKv QfJ QcM QhH Q1S QrP QTm QCo Qckr QciI QA9 QkU Qni Qax Qbl QcG0 QHl Qcks Qckt Qckm.
Import QbQL QcI QJ Qaf QT QN QcR Qa3 Qg7 Q5p QaF Qak QaG QQ QG Qaa Qab Qbp Qad Qap Qae QavP Qbq QaU QZ QbI QtB Qdk ProtectedGlobal QU.
Import QNR Qbw Q75 QdP Qag Qac Qao QDT QbQN Qckk QbQM QY Qjd.
Import extra.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Import SourceSemantics.
Import Qcki QuL Qckl QcG3 Qai QaF QcR Qaj.

Import QGX QcZC Qckl Qckv Qckt Qckk QbQL Qckm Qd2N QcZ2 Qck QcP Qabs Qczr Qczq Qd0L Qd0M Qd0j Qd0k Qd0l Qd0m.

Import Qd0o QVA Q0f.

Import Qd0p QIO QbJj QaEz QbE QaT QaF3 QbPe QczO Qcm5 QczN QcG Qdx Qcs Ql3 Qcq QcyN QczP QczQ QczR QwD Qj5 QhF Ql7 Qb9 QcL QaH Qa5 Qio Qcj Qbb QaW Qbd QbN Qax QfO Qft QaS QcY QaI Qczg Qczh Qckx Qclg Qckg Qb5q Qb5u Qckw Qczj Qcho Qfn QcSJ Qxs Qd2K Qd2L.

Import Qcyw Qczl QciE QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj Q1t QxU QYY QOB QTU Qyh QiW QRs Qrq Qqv QyC Qce QAF QnP Qbw QvT Qf8 QP8 QqP QCu Qb7 QdD QSO QbR QbZ Qa3 Qks Qau QiC Qaj QfH Qdk Qe3 Qv7 Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QSa QzT QvV QI7 QIp QnK QeH Qh4 Qcf Qfc QMV QG QdQ Qbi QuR QMA Qd2W Qbz Qbs Qcl QcM Qoi QmL QlG Qa9 Qlr QxN Qpp QmW QUd QVO QdG QUa Q9M QZh QM4 QaK Qiy Qak QaG QbI QaC QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln QkT QgI QRx Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC QcPj QcVA Q49 QmF QeC QLM QMP Qcy Qba QeE Qan QnX QoF QYs QdV Qas QYt Qczc Qcyv QcT8 QczX QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QTN QYW Q6R QT9 QnJ Qkx QlU QbC QaM QRr Qcm4 QczM Qczd Qczf Qczi Qczn QcyO Q77 Qcu4 QeW Qb5 Qt5 Qbv Qi1 Qczp QdF Qd0q QuY Qcsl QczS Qaur QbNU Qmt Qd0r Qd1h Qd20 Qd2Q Qd2P Qd2J Qd2N Qd2R Qd2L Qd0n Qd1m Qd2I Qd2S Qd2M Qd2F Qd2T Qd1g Qd2X Qd2E Qm7 QNS QCy Qd2V Qd2a Qcze Qd2Y Qd2b Qd2c Qd2r Qd2q Qd2s Qd2U Qchq.


Import QaJ QaX Qf4 Qb5u QmT QbF QaL Qcu Qmq Qoy Qb5q Qpk Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaf Qat QaE Qiv Qci8 Qci9 Qb8j Qh0 QIe QkK QSD QGX Qxs QdW QfT QcZ9 QcYp QcYq Qp7 Qb8g QiI Qam QadN QciC Qcho QciD QcZB QciA QcUt Qxh Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh Qcld Qclf Qckx QcjN QvL QlD Qia Qj1 Qjf Qie Qcj7 QKw QaA QbG Qaz Qb3 QbY.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae QciI QMf QciJ Qr0 QMv Qah Qir QciK Qcki QuL Qckr QIR Qn7 Ql7 Qac Qar QhH Q1S Qcks QN Qckv Qckw Qckm Qckt Qcku QdC Qcko Qckq QcI Qao QcR QcG0 QaU QcjC QcJZ Qgd QYQ.
Import asm.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Import lemmas.
Import QcM Ql7 Qjg QeW QaI QaR.
Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.
Import Qchj QFF Qauu.
Import list.
Import Qchk Qchl Qbj.
Import QavP QadL QadM QadK QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG Qaf Qag Qac Qaa.
Import QuL QavR QcGf Qar QT QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 QcJ QN Qaq Qad Qam QadN Qct Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj Qcho Qay QkU QUa Qg7 Qb8g QciD Qcht QzT QfT QcZ9 QiI QMA Qczk QaR QayZ QbR QbG QaA QiC Qci8 QvL Qae QvV Qckw Qckx Qclg Qczl QciE Qd2p QV6 QdC QcyN Qd2t Qd2S QuY QxV Qln.
Import SourceSemantics.
Import Qmo Qay Qav QkH QPk Qwl QZm QLK QYb Qb0 QmY QbE QdY Qa4 QDh Qdl QmP QJb QJU QaT Qax QOG Qah1 Q7l Qbk QcG Qdx QcY Ql3 Qcq Qw5 Qpp QvI Qat QaE Qcs QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh QiW QcR QRs Qrq Qqv QyC Qce Qam QAF QnP Qbw QvT Qf8 QP8 QCu.


Import Qb7 QdD QSO QT QbZ Qks Qbh QaF QfH QaL Qdk Qe3 Qv7 Qbn Qjs QBD QFF QQJ Qeh QSa QzT QvV QI7 QcJ QIp QnK QeH Qh4 Qcf Qfc QMV QG QdQ Qct QlB QcQr QcP4 Qln QxV QcUq QwU QcVi QcUk QaH Qcpx QMv QMA QUd QVO QaU QdG QUa Qaq.

Import Q9M QZh QM4 QaK.

Import Qak QaG QbI.

Import Qr0 QHL Q1h QSt QZN Qts QgG QbmP QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE.



Import QnX QoF.


Import QYs QdV Qas QYt Qcyv QczS QcT8 QczX QPS Qcyr Qa7 QXF QTN QYW Q6R QT9 QnJ QfT Qkx QlU.


Import QRr Qcm4 QczM Qczd Qcze Qczf Qczi Qczn QcyO Q77 QiI QcJZ QuL QaV Qgd Qcu4 QeW Qb5 Qt5.


Import Qczp Qn7 QdF QdBo Qczo Qb6 QcqB Qcpu Qcps Qbz Qn6 QmW Qauu Qaur Qd6m Qczc QdAq Qd7i QdAh QdAr QdAs QdBn QdBp QdBq Qf0 QdAt QmS QcM Qcq0 Qcq4 QCW QdBx QbQQ Qd2W QdBy Qd2q Qd2r Qd2t Qd2b QdC2 QdBr QdBs QdBv QdBw QdBu Qda.

Import QlJ Qdy Qfo QiS QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD QzF QCf Qy5 Qea Qbx QDl QBG QbX Qbu Qzr Qmd QcI QD2 Qaa QaM Q17 Qzt QaCr QaCs Qpy Qud Q5W Qhu Qe6.

Import Qva QbC QPA QD9 Qcn Qde QaI Qap QcB Qab Qan Qao Qai QaQ Qaj Qau Qjy Qiy QcoA Qpx QwM Qdi Qdn Qaw QEg Qky Qeb QayJ QfF QFy QxJ QbR QjP Qah QbG QiC QQb QaY QaN QQ Qi1 QdN Qfk QmI Qbv QuJ QJ QcW QN Qad Qbp Qbi Qtc Qae QrA QAW QYe Qb31 QQg QhQ Q7F QqP QTo Qmb QaR QdA QcGA QcGI QcGC Qac QdC QJ5 QaC QcG6 QcG9 QcG5 QcGJ QYg Qb3k QTd QbQN Qag QcGK QcGl QNS QZ QY QU QsI QcG8.
Import panSem.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.
Import QCR Qb3M Qaj QiD QMD QTT QcGm QDn Qaz.
Import Ast HostMemory.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf QmR Qk6 Qas Qab.
Import finite_map alist.
Import QN QT QJ Qax Qao Qck Qb7 QaL QdO QG Qam QcP QgH QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ QbD QmI Qdt QiS QdU QaK Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY QHa Qud QwM Qgx QbV QcoC QcoB Qwy QagU QCy QiI QRd QcoD QdC7 QdC8 QdC9 QcoE QH0 QvI Qaf Qaq QcM Qi1 Qa7 Qt5 QeC Qew Qer QdK Qik QlU Qkx Qas QaI Qbb Qae QaQ QpL QcyO Qbv Qlr QxN Qpp QmW QcoU Qd0r Qd1g Qd0n QczS QlS QmS Qn6 QcGI Qvp QIZ Qah Qa9 QeE QdC Qir QhF Ql7 Qfn QiD QcI6 QmE QdA Qchj QeW Qfy Qn7 QdF Qbs Qf3 Qcl Qan QgE Qcd Qee QaH Qmt Qczp.

Import Qcpm Qcpl Q8b Qcpo Q9l Q7Z QcqQ QcqP Qby Qcb Qa8 Qf0 Qcd Ql7 QcM QvC QcqN Q8w Qd6n.

Import Qd6o QcqB QcqE Qec Qcq0 Qcq4.

Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu Qzr QbF QcK.

Import QD9 Qa0 Qo9 QPA QaF1 QaF0 Qae QaF2 QgV QG QMm QbI Qaj QgS QfW QcI Qac Qaf Qad Qsh Qau QaO.
Import ffi.

Import Qbv QEg QuJ QmW Qi1 QdN QmI QrA QAW QYe Qi2 Qfk QaY QaN QaB Qfu Qam Qbi Qad Qbp QbR QjP QaV QaL QcK QPA QY QQb QU Qab QZ Qav Qae QQ QG QN QT QJ Qaf Qaa Qac Qauq Qts Qah.
Import words alignment.
Import QaA QaB QfJ Qbp5 Qar QY QT Qa3 QU Qcc Qbf Qe0 Qau QbG Qbe Qaj QaM QbB Qa4 QQ Qi1 QcI QaL QmW Qbv Qab Qai Qav3 QFF QbD Qaf QbnM QJ QaV QJ7 Qpx Qac Qfy QeW Qcs3 QcSh QgB Qfc Qaa QaR QN Qaq Qas QG Qaz Qxz QbO Qbp QVA Qauu Qaur Qbpw QaS QcM QagW.
Import alist.
Import option.

Import Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL Qcpu Qad Qa1 QcX QT6 Qcq0 Qcq4 Qcpx Qcps Qf0 Qap Qy0 Qd7g QfN QHg QaR Qd7h QcqB QAw QVT QRq QaH QdM Qyy QaS Qae QnZ Qkm Qqm QrA Qbpw Qcs4 Qauu Qaur Qan Qa5o Qdt Qm2 Qak QY QCW Qfc QNE Qfa QaWQ QcI Qauq Qdn Qag QbD Qdu QlR Qcze QdAq Qd7i QdAr QdAs Qb3o QD9 Qzr QPA QcG3 Qab QsP QaD QbF Qo9 QdC6 QdBy QdBx QdCA QdBu QdCB Qvs QZg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6u QFM QvC QSb Qd6o.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;
first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdCC QdN0 QdN1 QdMz.
Theorem YkiL input ctxt s0 k lower(site ret:S)els msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yb1 start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->
Yjj6 start(lower+1) ->Yjj7 start(lower+1) ->YkiG start(lower+1+1+1+1) ->
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf els One ->
let e:=set_locals els(dec_clock site)in
Ya e(strlit "msg")msg ->Ypq e msg ->Yj e msg 24=Word(n2w 0) ->Yo e packet ->
evaluate(Ybf,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->
Yjk6 start(lower+1+1+1+1) ->Yj ret packet 24=Word(n2w 0) ->Yj ret packet 16=Word(n2w 0).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Kept Rsc Enter e Me Region Null Top Run Time Kept24 Cell.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybf e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At0)as Mape.
destruct(YkiK e ret msg packet(proj1 Mape)Me Region Null Top Run)
as(route&stop&ls&rt&dep&v&AtR&ToB&Mr&Outr&Room&Layout&Span&Zero&EnterD&RunD&Td&Kind).
pose proof(Yn _ _ _ _ _ _ AtR ToB)as VisB.
pose proof(Yn _ _ _ _ _ _ At0 VisB)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mroute.
assert(Sub:reached create_branch route(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]. }
assert(Empty:Ybh dep)by exact(Ytf _ _ dep _(strlit "evm_empty")
(YeE _ _ _ _ _ _ _(strlit "evm_empty")D(Yn _ _ _ _ _ _ Rb Sub) (or_introl eq_refl))RunD).
pose proof(range_payload_package input ctxt s0 k lower D U P Rest)as Pack.
pose proof(YLH start(lower+1)M Base U P)as Sources.
destruct(Yjjz input ctxt s0 k(lower+1)route msg packet ls rt v dep D U P Sources Pack Rb Mr Outr EnterD RunD ltac:(lia))as(Fit&KeepD).
pose proof(w2n_lt Yz)as Limit.
assert(Off:forall i,i<=88 ->w2n(packet+n2w i)%w=w2n packet+i)by(intros i I;apply Yq;lia).
assert(Route16:Yj route packet 16=Word(n2w 0))by exact(Zero 2 ltac:(lia)).
assert(Dep16:Yj dep packet 16=Word(n2w 0)).
{ rewrite<-Route16;unfold Yj;apply KeepD;unfold YB;rewrite Off by lia;lia. }
destruct Kind as[Coll|(c&mid&frame&post&last&ToC&FrC&Mc&Exec&Post&FrPost&Out&Named&Results&Final&Ticks)].
{ rewrite(Coll Empty);exact Dep16. }
pose proof(Yn _ _ _ _ _ _ AtR ToC)as VisC.
pose proof(Yn _ _ _ _ _ _ AtR Post)as VisPost.
pose proof(YaO _ _ _ _ VisC)as Tm;rewrite Run,Exec in Tm;cbn[snd]in Tm.
assert(Mid16:Yj mid packet 16=Yj route packet 16).
{ rewrite Route16,(Kept site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yj in*;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);exact Dep16. }
assert(Mid24:Yj mid packet 24=Yj route packet 24).
{ rewrite(Kept24 site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yj;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);apply KeepD;unfold YB;rewrite Off by lia;lia. }
destruct(Yjjq input ctxt s0 k lower site c mid els msg packet frame D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor
Rsc Enter Me Top VisC Mc Exec ltac:(lia))as(Rec&Low&Package).
assert(HeapC:exists hc,Yo c hc/\w2n stop<=w2n hc<=w2n Yz).
{ destruct(Yho(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))dep(w2n stop)v
(proj1 Mroute)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ stop(conj(table_heap_after _ _ _ _ Layout)(conj(N.le_refl _)(proj2(table_heap_span _ _ _ _ Layout)))))RunD)as(h&H&L1&L2).
exists h;split;[unfold Yo;rewrite(f_equal(@globals _ _)FrC:globals c=globals dep);exact H|exact(conj L1 L2)]. }
destruct HeapC as(hc&Hc&StopHc&HcLim).
destruct(classic(Yj mid frame 160=Word(n2w 0)))as[Good|Bad].
- destruct(Package Good)as(bs&tx&fence&first&front&hp&owns&rr&item&Front& (_&_&_&_&Pub&_) &_).
pose proof(N.le_trans _ _ _ StopHc(Front hc Hc HcLim))as StopFront.
pose proof(Yjk5 mid frame front stop hp _ StopFront Pub)as Fp.
exact(YkiI e ret route mid post last msg packet stop frame(Yjed owns msg item)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero
(conj Rec(conj Mid24(fun _=>ex_intro _ hp Fp)))Mid16 Cell).
- refine(YkiI e ret route mid post last msg packet stop frame(fun _ _=>True)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero _ Mid16 Cell).
exact(conj Rec(conj Mid24(fun G=>False_ind _(Bad G)))).
Qed.
End QdN2.

Module QdN3.

Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QlB QcQr QcP4 Qln QxV QcUq QwU QcVi QcUk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.
Import QgH QPS Q9M QTN QZh QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcyr Qcys QcGQ QgH Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcm4 QczM Qczd Qcze Qczf Qczi Qczn QcyO Q77 QiI QcJZ QuL QaV Qgd Qcu4 QeW Qb5 Qt5 Qbv Qi1 Qczp Qn7 QdC Qah QdF Qmb QdBo Qczo Qb6 QcqB Qcpu Qcps Qbz Qn6 QmW Qauu Qaur Qd6m Qczc QdAq Qd7i QdAh QdAr QdAs QdBn QdBp QdBq Qf0 QdAt QmS QcM Qcq0 Qcq4 QCW.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;
first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdBr QdN0.
Local Example open_keeps_heap_top:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")10)Yfs=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkiM input ctxt s0 k lower(sc ret:state 64 HostMemory.HostMemory)els msg ptr packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yb1 start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->
reached QG.entry_call start YcS sc ->
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybf els One ->
let e:=set_locals els(dec_clock sc)in
Ya e(strlit "msg")msg ->Ypq e msg ->Yj e msg 24=Word ptr ->sourceBase<=w2n ptr ->Yo e packet ->
evaluate(Ybf,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->
 
(forall bo arr pl rows n bs ws key tx log buf dir floor fence first stop p child front s z x y head finish out,
reached QG.entry_call start Yax p ->
QPS.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
Yo p front ->YjiZ p s z x y head finish out ->lower+1+1+1+1<=clock finish ->
Yjia bs tx msg fence first front pl bo arr log buf packet head) ->
Yj ret packet 24=Word(n2w 0) ->Yj ret packet 16=Word(n2w 0).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rc Enter e Msg Region Cell Low Top Run Time Rows Pub.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybf e)by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yjiq e ret msg ptr packet(proj1 Me)Msg Region Cell Low Top Run)
as(w&lw&mid&frame&post&res&brim&Route&Mw&WP&Men&Body&Post&FrPost&Out&Results&Final&Room&Layout&Span96&Zero&Named).
set(en:=set_locals lw(dec_clock w))in*.
pose proof(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Route)WP)as Down.
change(reached Ybf e Ych en)in Down.
pose proof(Yn _ _ _ _ _ _ At Down)as Ren.
destruct(YjLD en mid msg frame(YP _ _(proj1 M)_ _ Ren)Men Body)
as(o&ls&rt&child&t&last&OpenAt&Mo&Mso&Ent&Open&EP&Tail&FrMid& ->).
set(p:=set_var(strlit "child")(ValWord frame)(set_locals(locals o)t))in*.
pose proof(Yn _ _ _ _ _ _ Ren OpenAt)as Ro.
pose proof(Yn _ _ _ _ _ _ Ren EP)as Rp.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Down EP))as Tr.
rewrite Run,Tail in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ Tail)as Tl.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ Down EP))as Te.
assert(Tp:lower+1+1<=clock p)by lia.
assert(Tsc:lower+1+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
pose proof(YQx input ctxt s0 k sc lower D U P Systems Txs Rest Rc Tsc)as Facts.
destruct(YOp input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD9 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mi&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mi,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YXJ input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjLE input ctxt s0 k lower sc els w lw o ls rt frame t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Mo Mso Ent Open
EP ltac:(change(lower+1+1<=clock p);lia) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))
as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&pk&stop&Pk&OpenS& (Order&ChildLinks) & (b&Rb&_&Pl) &Ts&Dir&Later).
assert(pk=packet)by(pose proof(eq_trans(eq_sym Pk)Top)as E0;injection E0 as E1;exact E1).
subst pk.
change(QPS.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p frame)in OpenS.
destruct(YjKa input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))as(tx1&dir1&Ts1&DirS&Area).
pose proof(eq_trans(eq_sym Ts)Ts1)as E1;injection E1 as<-.
assert(dir1=dir).
{ destruct Later as(_&_&_&Names);pose proof(Names(strlit "bal_accounts")ltac:(cbn;tauto))as Nd.
pose proof(eq_trans(eq_sym(eq_trans Nd DirS))Dir)as E;now injection E. }
subst dir1.
 
assert(WsN:exists world,FLOOKUP(globals p)(strlit "ws")=Some(ValWord world)).
{ destruct OpenS as(_&_&_&_& (_& (w9&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w9;exact Wn. }
destruct WsN as(world&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun _ _=>True)world bs).
assert(Clear:@QczM.reads_clear W bs tx msg p)by(intros h9 os fs wrs _ _ _ _ r _ _ b9 len c9 k9 Pc;destruct Pc).
assert(Bounds:forall b9 len,@read_piece W b9 len ->88<=w2n b9/\24<=len/\w2n b9+len<=w2n tx)by(intros b9 len Pc;destruct Pc).
assert(Kept:@reads_kept W log(@QczM.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b9 len Pc;destruct Pc|split;[intros b9 len a Pc;destruct Pc|split;[exact Wn|]]].
destruct OpenS as(_&_&_&_& (((h9&_&_&_&_&_&_&_&_&_&_&_&BsN&_) &_) &_) &_);exact BsN. }
 
pose proof(table_heap_after _ _ _ _ Layout)as Brim.
assert(FrontAt:Yo p brim).
{ unfold Yo in Brim|-*.
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord brim));rewrite(YbG(strlit "heap_ptr")_(Ybx(strlit "heap_ptr")10)Yfs open_keeps_heap_top(set_locals ls(dec_clock o))t _(proj1 Mobs)Open).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord brim));rewrite(f_equal snd Mo:globals o=globals en);exact Brim. }
pose proof OpenS as(Places&_&_&Slots&_).
pose proof(eq_trans FrPost FrMid)as Fr.
assert(Lower:w2n YG<=w2n msg).
{ pose proof OpenS as(_&_&_&_& ((Gp&_) &_) &_).
pose proof Places as(_&_&PlLo&PlBs&KBo&KArr&ArBuf&BufTx&_&BsKey&_).
pose proof Gp as(_&_&_&_&_&_&_&TxHi&TxFe&FeMsg&_).
clear -PlLo PlBs KArr ArBuf BufTx BsKey TxHi TxFe FeMsg;lia. }
assert(PacketKept:Yjif p packet(lower+1+1+1+1)).
{ exact(@Yjig W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p frame
D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)FrontAt
(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)). }
assert(Keep:forall q,q=16 \/q=24 ->Yj mid packet q=Yj en packet q).
{ intros q Q;pose proof Room as RoomE;pose proof Span96 as SpanE.
assert(TopLow:w2n brim<=scratchStart)by exact(proj2(table_heap_span _ _ _ _ Layout)).
assert(Slot:w2n(packet+n2w q)%w=w2n packet+q)by(apply Yq;pose proof(w2n_lt brim);lia).
destruct(YXI input ctxt s0 k o ls rt t frame lower D U P Ro Ent Open
ltac:(change(lower+1+1<=clock t)in Tp;lia)msg Mso ltac:(lia))as(_&HeapT).
unfold Yj.
transitivity(memory last(packet+n2w q)%w);[exact(f_equal(fun m=>m(packet+n2w q)%w)(f_equal(@memory _ _)FrMid))|].
transitivity(memory p(packet+n2w q)%w).
- exact(Yjih input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p last frame
D U P Seeds Rp OpenS Tail ltac:(lia) (fun s z x y head finish out Route Late=>PacketKept s z x y head finish out Route ltac:(lia))_ ltac:(split;rewrite Slot;lia)).
- change(memory t(packet+n2w q)%w=memory en(packet+n2w q)%w).
rewrite HeapT by(rewrite Slot;lia);exact(f_equal(fun m=>m(packet+n2w q)%w)(f_equal fst Mo:memory o=memory en)). }
pose proof(Keep 16 ltac:(auto))as Kept16;pose proof(Keep 24 ltac:(auto))as Kept24.
assert(Rec:YH frame)by exact(proj1(proj1 Slots)).
assert(Tables:Yj last frame 160=Word(n2w 0) ->Yjik bs tx msg fence first brim last frame/\Yjii last bs tx msg fence first packet/\Yjij last bs tx msg fence first brim frame/\Yjil last brim frame).
{ intro Good.
exact(@Yjip W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p last frame
D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)Tail ltac:(lia)FrontAt
(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)Good). }
destruct(classic(Yj mid frame 160=Word(n2w 0)))as[Good|Bad].
- assert(GoodL:Yj last frame 160=Word(n2w 0))by(unfold Yj in Good|-*;rewrite<-(f_equal(@memory _ _)FrMid:memory mid=memory last);exact Good).
destruct(Yjiv last mid bs tx msg fence first brim frame FrMid(proj1(Tables GoodL)))as(w0&item&owns&hp&Cache&Own&_&Fp&_).
exact(YkiI e ret en mid post res msg packet brim frame(Yjed owns msg item)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero
(conj Rec(conj Kept24(fun _=>ex_intro _ hp Fp)))Kept16 Pub).
- refine(YkiI e ret en mid post res msg packet brim frame(fun _ _=>True)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero _ Kept16 Pub).
exact(conj Rec(conj Kept24(fun G=>False_ind _(Bad G)))).
Qed.
End QdN3.

Module QdN4.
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

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdCk QdD0 QdN QdMz QdN2 QdN3 Qd6u QdD1 QdCC.
 
Definition YkiN(start:S)lower:=forall site ls ret out,
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower+13<=clock ret ->
Yj ret out 24=Word(n2w 0) ->Yj ret out 16=Word(n2w 0).
Theorem YkiO input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YmW start(lower+1) ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->Yjk6 start(lower+1+1+1+1+1) ->YkiG start(lower+1+1+1+1+1) ->
YkiN start lower.
Proof.
intros D start(Transfers&Bank)Hist0 U P Vectors Clears Kept24 Kept16 sc els ret packet Rc Enter Body Tfin Del.
set(caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals sc)ret)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(YQx input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))
as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YOp input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaD _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLf start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaC _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YRy input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDm start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrd.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YEH input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGm input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm5.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
 
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjGn input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)
as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as(Layout&_).
destruct(Later(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h9 G9;exact(Seeds h9 ltac:(lia))).
pose proof Layout as(Me&Region&Cell& [Zero|Else] &_).
all:assert(Visit:reached QG.entry_call start Ybf(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
all:assert(HpE:Yo(set_locals els(dec_clock sc))packet)by
(destruct(YAJ _ ret(ValWord packet) (YP _ _(proj1 M)_ _ Visit)Body)as(q&E&H);injection E as<-;exact(proj1 H)).
- rewrite Zero in Cell.
exact(YkiL input ctxt s0 k(lower+1)sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)(Yn1 start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1
(YjmO input ctxt s0 k(lower+1)D Hist0 U1 P1)(Yjlv input ctxt s0 k(lower+1)D Hist0 U1 P1)Kept16
Rc Enter Me Region Cell HpE Body ltac:(lia)Kept24 Del).
- refine(YkiM input ctxt s0 k(lower+1)sc ret els msg ptr packet D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)(Yn1 start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1 Rc Enter Me Region Cell Else HpE Body ltac:(lia)_ Del).
intros bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 tx9 log9 buf9 dir9 floor9 fence9 first9 stop p child front s z x y head finish out Rp Open Hp Route Time.
refine(QdC5.Yjjm input ctxt s0 k(lower+1)bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 msg tx9 log9 buf9 dir9 floor9 fence9 first9 packet stop front p s z x y head finish out child
D U1 P1 Seeds1(YiT _ _ Setters)(Yn1 start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Rp Open Route _ Hp).
destruct Route as(_&_&_&_&_&_&_&_&_&_&Run9);pose proof(evaluate_clock _ _ _ _ Run9)as Le;lia.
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
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.
Theorem YkiP input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->forall lower,lower<=clock start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YkiN start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YzK input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjmc input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjKH input ctxt s0 k(lower+1)D U P Seeds
(Yjt6 start _(Yjt7 input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjJv input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave
(Yk0W input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)
Places Rb Cat Raw Stb Rcs At Time))). }
exact(YkiO input ctxt s0 k lower D Meter(YjZd start(lower+1)Meter)U P Vectors Clears
(Yjma input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1)
(YkiH input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1)).
Qed.
End QdN4.

Module QdN5.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qam Qbu Qao QR0 Qft QfO Qcs QbN Qgx Qbx Qbl.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qdx QaG Qac QaK Qax QzU QW5 QM2 QQD QLm QcGr QXr QVf QW3 Qel Qcb Qak QZG QBL Q0J QT6 QvF QaN Qka QcY Qcpo Qcpp Qcpq QEb Qcq4 Qcq0 QaU QOV QagK QcqE QcqK QcqF Qbw Qao QcqN QcqA Qds QacL QdP Qbh QacM QcqD Qcq9 QcqB QcqC Qcq8 Qa0 QOT QaV QcmP QcqQ QcqM.

Import QcqU Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka.

Import QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r QcqV Qfy QdF Qee Ql7 Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r QNG Qac Ql7.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO QzU Qagc Qcq7 QVf QQD Qbx Qbl Qax Qcq8 Qka Qcq9 Qb3A Qb8p.

Import Qcpu Qcps Qcpx Qcq4 Qcq0 Qfu QbL Qjm QdMj Q8w QcqV QyP QcqA QcqF QcqK.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guestAst Yi.
 
Lemma YkiQ(s v:S)out hp:
mapped s ->Ya s(strlit "out")out ->Yj s out 16=panSem.Word(n2w 0) ->Yo s hp ->w2n hp<=w2n Yz ->
caller_path YjAN YjAO v Y7A s ->
Ya v(strlit "logs")hp/\Yj v hp 0=panSem.Word(Yab hp(n2w 24)) /\Yj v hp 8=panSem.Word(n2w 0) /\
exists top,Yo v top/\w2n hp+24<=w2n top<=w2n Yz.
Proof.
intros M Out Slot Hp Lim Path;rewrite YjAb in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(Qb8p.loaded_word s _ _ _ _(Ybd s _ out(n2w 16)Out)Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
set(s1:=set_var(strlit "logs")(ValWord(n2w 0))s)in*.
assert(G:eval s1 YjAY=Some(ValWord(n2w 1))).
{ unfold YjAY,s1;cbn[eval set_var set_locals locals lookup_kvar];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;rewrite G in Test.
change(evaluate(YjAZ,s1)=(None,a))in Test.
destruct(Yq6 _ _ _ _ _ Test)as(vs&pc&ls&sh&val&z&A&L&Run&Ea).
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(Yai s1 _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YdKx(set_locals ls(dec_clock s1))z hp val(proj1 M)Hp Lim Run)as(esz&cap&_&_&Top& (Lo&Hi) & -> & (Fit&_) &C0&C8&_).
assert(Ha:Ya a(strlit "logs")hp/\memory a=memory z/\globals a=globals z)
by(rewrite Ea;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]).
destruct Ha as(La&Ma&Ga).
assert(Hv:Ya v(strlit "logs")hp/\memory v=memory a/\globals v=globals a).
{ destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(YUS _ _ _ _ Last eq_refl)as ->.
destruct(Yb4b _ _ _ _ _ Status)as[Yes|No].
- destruct(YcX _ _ _ _ Yes)as(w&_&->).
split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact La|auto].
- rewrite evaluate_eqn in No;injection No as<-.
split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact La|auto]. }
destruct Hv as(Lv&Mv&Gv).
split;[exact Lv|unfold Yj in*;rewrite Mv,Ma;split;[exact C0|split;[exact C8|]]].
exists(Yab(Yab hp(n2w 24))(esz*cap)%w).
split;[unfold Yo;rewrite Gv,Ga;exact Top|lia].
Qed.
Section Empty.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Ya9 start ws.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Hypothesis Writes:forall b len,Yhl bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Hypothesis After:w2n tx<=w2n out.
Hypothesis Own:Y7 caller bs tx msg fence first(fun p l=>p=out/\l=96).
Hypothesis Slot:Yj caller out 16=panSem.Word(n2w 0).
Let Y:=fun(b:word 64)(len:N)=>O b len \/(b=out/\len=96).
Lemma YkiR:w2n out+96<=w2n Yz.
Proof. pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit);pose proof(proj2(proj2(Fit out 96(conj eq_refl eq_refl))));lia. Qed.
Lemma YkiS:forall u,caller_path YjAJ Y7A u Yb0 caller ->memory u(out+n2w 16)%w=memory caller(out+n2w 16)%w.
Proof.
pose proof YkiR as Room.
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:Y7 caller bs tx msg fence first Y).
{ refine(Yd0 caller bs tx msg fence first _ Y _
(YPH caller bs tx msg fence first O O(fun p l=>p=out/\l=96)_ Own)).
- intros b len[A|A];[now left|right;now right].
- exact(Yd0 caller bs tx msg fence first O _(fun b len A=>or_ind(fun H=>H)(fun H=>H)A)(proj1(proj2 P))). }
assert(L:Yrc Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(QcqV.YjCv O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
assert(PY:Yol Y ws item bs pl rows n bo arr tx log buf msg fence first caller)by exact(conj(proj1 P)(conj J(proj2(proj2 P)))).
pose proof St as(Scr&_&Early0&_).
assert(Off:w2n(out+n2w 16)%w=w2n out+16)by(apply Yq;pose proof(w2n_lt Yz);lia).
assert(Old:forall b len,YyX bo rcs j b len ->w2n b+len<=w2n out)
by(intros b len B;pose proof(Writes b len(or_introl B));lia).
assert(Addr:QcqN.credit_address Y bs bo log caller rcs j(out+n2w 16)%w).
{ left;destruct Layout as((K1&K2) &_&_&LogTx&_).
split;[exists out,96;split;[right;split;reflexivity|split;[lia|split;[lia|unfold YB;rewrite Off;lia]]]|].
intros b len B;right;rewrite Off;pose proof(Old b len B);lia. }
intros u Path.
refine(YjAt caller bo(out+n2w 16)%w(path_mapped _ _ _ _ M0 Root)(proj1 Early0)_ _ u Path).
- intros i In Eq.
assert(B:YyX bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
pose proof(Old _ _ B)as Bad;rewrite<-Eq,Off in Bad;lia.
- intros p args _ Here w b ls rt r t At Same Enter E Finish.
unfold YjAp in*;rewrite<-Same.
exact(credit_memory Y ws item bs pl rows n bo arr tx log buf msg fence first L(proj1 World)start caller M0 Base Root Scr
(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World L Ends)
be0 rcs skey fee j(YjBr Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller St)Early0
(prefix_held Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World L Ends)
PY p args Here _ Addr w b ls rt r t At Enter E Finish).
Qed.
Theorem YkiT:forall en,reached Yb0 caller(Yh guestFn_encode_receipt)en ->YjAh en.
Proof.
intros en At.
pose proof(path_mapped _ _ _ _ M0 Root)as Mc;pose proof YkiR as Room.
destruct(YjAW caller en Mc At)as(u&v&ls&rt&Up&V&Enter&Eq).
assert(Out:Ya u(strlit "out")out)
by(unfold Ya;rewrite(path_local _ _ _ _ _ _ Up(proj1 YjAk));destruct Storage as(_&_&_&_& (Out&_) &_);exact Out).
assert(Floor:YjA(Yks(w2n out+96))caller).
{ pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
exists h;split;[exact Hh|split;[exact(proj2(proj2(Fit out 96(conj eq_refl eq_refl))))|exact Lh]]. }
destruct(Yo9 YjAJ Yb0 caller u Y7A _(proj2 YjAk)
(proj1 Mc)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Up)eq_refl)as(hp&Hp&Low&Hi).
assert(Su:Yj u out 16=panSem.Word(n2w 0))by(unfold Yj;rewrite(YkiS u Up);exact Slot).
pose proof(path_mapped _ _ _ _ Mc(cut_path_reaches _ _ _ _ _ Up))as Mu.
destruct(YkiQ u v out hp Mu Out Su Hp Hi V)as(Lv&_&C8&top&Ht&Fit&HiT).
pose proof(YP _ _(proj1 Mu)_ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")hp)by(rewrite Eq;exact(YjAX v hp ls rt Cv Lv Enter)).
assert(Front:w2n YG<=w2n out)by(destruct Layout as((K1&K2) &_&B1&B2&_&Fr&_);lia).
intros h Hh _.
assert(h=top)by(unfold Yo in Hh,Ht;rewrite Eq in Hh;change(FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord h))in Hh;rewrite Ht in Hh;now injection Hh);subst h.
exists hp;split;[exact Le|].
assert(Count:Ynd en hp=0).
{ rewrite Eq;change(w2n(Qbz.Yaa(memory v)hp 8)=0);unfold Qbz.Yaa;unfold Yj in C8;rewrite C8;reflexivity. }
pose proof(w2n_lt Yz)as Bound.
assert(Safe:forall i,i<=8 ->Yr6 YG top(hp+n2w i)%w).
{ intros i I;split;[|left];rewrite Yq by lia;lia. }
unfold YDK,Yj9f;rewrite Count.
split;[exact(Safe 0 ltac:(lia))|split;[exact(Safe 8 ltac:(lia))|split;[split;[lia|intros i I;lia]|intros i I;lia]]].
Qed.
End Empty.
End QdN5.

Module QdN6.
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

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yeu YbfF Ybf Yhe.
Import QdMy QdN4 QdN5.
 
Theorem YkiU input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YkhX start lower ->YkiN start lower ->forall caller,reached QG.entry_call start Yeu caller ->YkiF caller(fun _=>True).
Proof.
intros D start Ends U P Packets None caller At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YkiE start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(YdW6 start _ ret out M Base In0 Run)as Sponge.
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&
(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&
World&Layout&Storage&Pk&_&Writes) &After&Tables).
rewrite<-Eq in Storage,Pk,Tables.
exists out;split;[exact Out|split].
{ pose proof Tables as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
exists h;split;[exact Hh|split;[exact(proj2(proj2(Fit out 96(conj eq_refl eq_refl))))|exact Lh]]. }
split;[rewrite Eq;exact Sponge|].
intros _ en Re.
assert(Out1:o=out/\Yj caller out 24=panSem.Word del).
{ pose proof Storage as(_&_&_&_& (Out1&Cell&_) &_).
assert(E:o=out)by(unfold Ya in Out,Out1;rewrite Out in Out1;now injection Out1).
split;[exact E|rewrite<-E;exact Cell]. }
destruct Out1 as(-> &Cell).
assert(Late:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+1<=clock t)
by(intros p s r t A E;pose proof(Ends p s r t A E);lia).
destruct(classic(del=n2w 0))as[Zero|Nz].
- assert(Slot:Yj caller out 16=panSem.Word(n2w 0)).
{ rewrite Eq;refine(None site ls ret out Rs Enter Run ltac:(lia)_).
rewrite Eq,Zero in Cell;exact Cell. }
exact(YkiT O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk Late Writes After Tables Slot en Re).
- exact(YkhW O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk Late Nz en Re).
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
 
Theorem YkiV:covered_starts(fun _ _ s0 k=>
forall caller,reached QG.entry_call(set_clock k s0)Yeu caller ->YkiF caller(fun _=>True)).
Proof.
refine(YkhQ 14(fun input ctxt s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yeu caller ->YkiF caller(fun _=>True))_ _ _).
- refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
refine(YkiU input ctxt s0 k 0 D _ U1 P1(YkhZ input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)(YkiP input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)).
intros p s r t A E;exact(YkhS 14 s0 k p s r t Late A E).
- intros input ctxt s0 k _ All caller At.
destruct(All(raised 14 caller)(YMD 14 _ _ _ _ At))as(out&Out&Floor&Sponge&Logs).
exists out;split;[exact Out|split;[exact Floor|split;[exact Sponge|]]].
intros Del en Re;exact(Logs Del(raised 14 en)(YMD 14 _ _ _ _ Re)).
Qed.
End Facts.
End QdN6.

Module QdN7.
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

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk QdMw QdMx QdN6 QdMh Qld Qrp QEA QbS QkJ QEM Qam Qck Qax Qbk QaT Qao Qaa Qko Qa7 QAV Qbr QdI9.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",5200000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match Ymv(Yja receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:Ymv(Yja receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qc9.YbL t(Yh guestFn_logs_bloom)5200000000000000000000) ->
Yb2 enc en enc receipt_price.
Proof.
intro Bloom;refine(YWv enc en _ 2(YHM enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Yfi,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=YxL f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(YqF enc_header enc_name)(functions guestAst)=true/\forallb(YaG(YhU enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU enc_header(fun _=>false))(fun _=>true)QG.entry_call=true/\enc_header enc=true/\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true/\Ye7 out_mark enc_call calls_no_enc QG.entry_call=true) /\
YeZ out_mark QG.entry_call=[Yeu] /\
(forallb(YaG enc_call later_calls)(functions guestAst)=true/\
forallb(fun p=>excludes_site enc_call later_calls p)(YeZ YIW QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yi ->reached QG.entry_call start enc en ->
exists caller,reached QG.entry_call start Yeu caller/\reached Yb0 caller enc en.
Proof.
intros C At;destruct encoder_checks as((D&P&Top&Hit&Off) & (Closed&Init) &Only&Ex&Tail).
destruct(Yf8 enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)
as(site&v&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> &_);exact N).
assert(Bad:Ye7 out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> &_).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yfm _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q&u&Cut&Ru&Way).
pose proof(Yc5 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YP _ _ C _ _ Ru)as Cu.
destruct(YkCx YIW _ _ _ _ Way)as[(site1&R1&K1)|(m&t&Mm&R1&R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(QiA.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(Yn _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc5 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaT enc_call later_calls Ex _ _ _ _(YP _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:YjF enc receipt_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YkiV Yc3 YfK)));intros input ctxt s0 k(Facts&Callers).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
End QdN7.

Module QLC.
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
Import Qfp Qvx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Lemma YkiW root(start:state 64 F)p q a b:floor_ok p=true ->Yb2 root start p a ->
(forall s u:state 64 F,mapped s ->evaluate(p,s)=(None,u) ->room u+1<=room s) ->Yb7 C root start q b ->Yb7 C root start(Seq p q) (1+(a+(b-C))).
Proof.
intros Ok P Less Q s Re M H r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Rp.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P s _ _ _ Rp M L Nt J)as Le;injection W as<-.
split;[|intro R;exact(proj2(YhK p s u _ Ok M H L R))].
unfold owed;destruct(resumes(Some z))eqn:R;[pose proof(proj1(YhK p s u _ Ok M H L R));change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|change(1+j+0<=1+(a+(b-C))+C*room s);lia].
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
pose proof(P s _ _ _ Rp M L ltac:(discriminate)J)as X.
destruct(YhK p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(Less s u M L)as Lt.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M)Hu _ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
 
Lemma YkiX root(start:state 64 F)key sh f args q a b:
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb2 root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Yb7 C root start q b ->
Yb7 C root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q s Re M H r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YhK _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb2 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Rules.
 
Definition copy_name:mlstring:=strlit "acct_copy".
Definition YV9(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,_),None))f[_]=>bool_decide(f=copy_name)|_=>false end.
Definition YkiY:=match Yh guestFn_acct_copy with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma copy_decl:FLOOKUP Yi copy_name=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkiZ {F} (s u:state 64 F)p:YV9 p=true ->mapped s ->evaluate(p,s)=(None,u) ->room u+1<=room s.
Proof.
intros Q M E;unfold YV9 in Q.
repeat match type of Q with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Q end.
apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite copy_decl in L;destruct(andb _ _)in L;[injection L as Lb<- <-|discriminate L].
match type of E with context[evaluate(body,?en)]=>
assert(Me:mapped en)by exact M;destruct(evaluate(body,en))as[o z]eqn:B;change(room s)with(room en)end.
rewrite<-Lb in B;clear Lb.
destruct o as[[]|];try discriminate E.
repeat match type of E with(if ?b then _ else _)=_=>destruct b;try discriminate E end;injection E as<-.
match goal with|-room ?x+1<=_=>change(room x)with(room z)end.
match type of B with evaluate(_,?en)=(Some(panSem.Return ?v),_)=>
assert(Lt:Ysq(globals z)<Ysq(globals en))end.
{ refine(alloc_takes(strlit "b")One(panLang.Const(n2w 56))YkiY _ z _(n2w 56)_ Me eq_refl _ B);[vm_compute;reflexivity|vm_compute;discriminate]. }
unfold room;lia.
Qed.
 
Section Quote.
Context {F:Type}.
Variable C:N.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable marks:prog 64 ->option N.
Fixpoint copies(p:prog 64):bool:=match p with
|Seq a b=>YV9 a||copies a||copies b
|If _ a b=>copies a||copies b
|Dec _ _ _ b|DecCall _ _ _ _ b=>copies b
|While _ b=>true
|_=>false end.
Definition Ykia p:=uses rate p||copies p.
Definition Ykib k sh f l:option N:=match rate f with Some n=>Some n|None=>if floor_ok(DecCall k sh f l panLang.Skip)then prices f else None end.
Fixpoint paid_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>match marks p with Some n=>Some n|None=>
if Ykia p then match p with
|Seq a b=>if YV9 a then(if floor_ok a then plus(Some 1) (plus(plain a) (option_map(fun n=>n-C) (paid_quote fuel b)))else None)else plus(Some 1) (plus(paid_quote fuel a) (paid_quote fuel b))
|If _ a b=>match paid_quote fuel a,paid_quote fuel b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus(Some(YI p)) (paid_quote fuel b)
|DecCall k sh f l b=>plus(Some(YI p)) (plus(Ykib k sh f l) (paid_quote fuel b))
|panLang.Call(Some(None,None))f _=>if YhI p then plus(Some(YI p)) (YkgT prices rate f)else None
|_=>None end
else if floor_ok p then plain p else None end end.
Variables(root:prog 64) (start:state 64 F).
Variable YUU:forall p n,plain p=Some n ->Yb2 root start p n.
Variable prices_ok:YiY root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Yb7 C root start body n.
Theorem paid_quote_ok fuel:forall p n,(forall q m,List.In(q,m)(marked_regions marks p) ->Yb7 C root start q m) ->paid_quote fuel p=Some n ->Yb7 C root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Mk Q;[discriminate Q|cbn[paid_quote]in Q].
destruct(marks p)as[m0|]eqn:Em.
{ injection Q as<-;apply Mk;destruct p;cbn[marked_regions];rewrite Em;left;reflexivity. }
destruct(Ykia p);[|destruct(floor_ok p)eqn:Fl;[exact(YzW C root start p n Fl(YUU p n Q))|discriminate Q]].
destruct p;try discriminate Q;cbn[marked_regions]in Mk;rewrite Em in Mk.
- apply YiR in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Mk Q)).
- assert(M1:forall q m,List.In(q,m)(marked_regions marks p1) ->Yb7 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_introl In)))).
assert(M2:forall q m,List.In(q,m)(marked_regions marks p2) ->Yb7 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_intror In)))).
destruct(YV9 p1)eqn:Cp.
+destruct(floor_ok p1)eqn:Fl;[|discriminate Q];apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
destruct(paid_quote fuel p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
exact(YkiW C _ _ _ _ _ _ Fl(YUU _ _ Qa) (fun s u M E=>YkiZ s u p1 Cp M E) (IH _ _ M2 Qc)).
+apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ M1 Qa) (IH _ _ M2 Qb)).
- assert(M1:forall q m,List.In(q,m)(marked_regions marks p1) ->Yb7 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_introl In)))).
assert(M2:forall q m,List.In(q,m)(marked_regions marks p2) ->Yb7 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_intror In)))).
destruct(paid_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(paid_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgR C _ _ _ _ _ _ _(IH _ _ M1 Qa) (IH _ _ M2 Qb)).
- destruct o as[[[dst|] [hd|]]|];try discriminate Q.
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YiR in Q as(x&y& [= <-] &Q& ->).
replace y with(y+0)by lia;refine(paid_call C _ _ _ _ _ _ _(Y2v C prices rate _ _ prices_ok rate_ok _ _ Q)Pure _);intros ? ? ? ? Bad;discriminate Bad.
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
unfold Ykib in Qa;destruct(rate _)as[a0|]eqn:R.
+injection Qa as<-;exact(YkgS C _ _ _ _ _ _ _ _ _(fun ps body rt D=>rate_ok _ ps body rt a0 D R) (IH _ _ Mk Qb)).
+destruct(floor_ok _)eqn:Fl;[|discriminate Qa].
exact(YkiX C _ _ _ _ _ _ _ _ _(fun ps body rt D=>prices_ok _ ps body rt a D Qa)Fl(IH _ _ Mk Qb)).
Qed.
End Quote.
End QLC.

Module QdN8.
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
Import QN QT Qc2 QG Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D QEM QkJ QbS Qat QQ QJ Qfp Qld.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Definition Ykic(l:list((prog 64->bool)*N))c g b:option N:=match List.find(fun a=>fst a(While g b))l with Some a=>Some(snd a)|None=>counted_loop_extra c 2 g b end.
Definition YMs l c:=normal_quote_using(Ykic l c)c.
Section Marked.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Y9N(l:list((prog 64->bool)*N)):Prop:=List.Forall(fun a=>forall p,fst a p=true ->Yb2 root start p(snd a))l.
Theorem YWi l c:YiY root start c ->Y9N l ->forall p n,YMs l c p=Some n ->Yb2 root start p n.
Proof.
intros Env Ls p n;apply YWx;[exact Env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
- intros extra E;unfold Ykic in E;destruct(List.find _ l)as[a|]eqn:Hit.
+injection E as<-;apply List.find_some in Hit as(In&Mk).
pose proof(proj1(List.Forall_forall _ _)Ls a In _ Mk)as B;intros s r t k R M Ev Ok W;pose proof(B s r t k R M Ev Ok W);lia.
+cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yapi(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(YWv root start c 1 Env p price P)].
- destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Marked.
Section Row.
Variables(plain:prog 64->option N) (prices rate:mlstring->option N).
Definition flat_call key sh f args:option N:=if floor_ok(DecCall key sh f args panLang.Skip)then prices f else None.
Fixpoint row_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>
if uses rate p then match p with
|Seq a b=>plus(Some 1) (plus(row_quote fuel a) (row_quote fuel b))
|If _ a b=>match row_quote fuel a,row_quote fuel b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus(Some(YI p)) (row_quote fuel b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YkgT prices rate f with Some n=>Some n|None=>flat_call key sh f args end) (row_quote fuel b))
|panLang.Call kind f _=>if YhI p then plus(Some(YI p)) (plus(YkgT prices rate f)
match kind with Some(_,Some(_,(_,h)))=>row_quote fuel h|_=>Some 0 end)else None
|_=>None end
else if floor_ok p then plain p else None end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YUU:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis prices_ok:YiY root start prices.
Hypothesis rate_ok:Yeh C root start rate.
Theorem row_quote_ok fuel:forall p n,row_quote fuel p=Some n ->Yb7 C root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|cbn[row_quote]in Q].
destruct(uses rate p);[|destruct(floor_ok p)eqn:Fl;[exact(YzW C root start p n Fl(YUU p n Q))|discriminate Q]].
destruct p;try discriminate Q.
- apply YiR in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(row_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(row_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgR C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
refine(paid_call C _ _ _ _ _ _ _(Y2v C prices rate root start prices_ok rate_ok _ _ Qa)Pure _);intros dst tag key h ->;exact(IH _ _ Qb).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgS C _ _ _ _ _ _ _ _ _(Y2v C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QLC.YkiX C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Row.
 
Definition row_price loops c l p:=row_quote(YMs loops c)c(Ycq l)400%nat p.
Fixpoint row_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match row_price loops c l p with Some n=>row_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque row_quote YMs Ycq.
Theorem Ykid loops c l p n:YiY root start c ->Y9N root start loops ->Yeh C root start(Ycq l) ->
row_price loops c l p=Some n ->Yb7 C root start p n.
Proof. intros E L R Q;unfold row_price in Q;exact(row_quote_ok _ c(Ycq l)C root start(YWi root start loops c E L)E R 400%nat p n Q). Qed.
Theorem Ykie loops c names:YiY root start c ->Y9N root start loops ->forall l m,Yeh C root start(Ycq l) ->
row_table loops c l names=Some m ->Yeh C root start(Ycq m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[row_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(row_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHV C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(Ykid loops c l p n E L R W).
Qed.
End Table.
End QdN8.

Module Qq1.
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
Import Qbc QzH Qaw QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY QaE Qqo Qc7 Qnn Qbm QDS Qiu QnH Qc4 QaJ Qgw Qa4 QfU Qu5 QbW Qat QN QT QU QQ QbS QcV QaX QJ QAQ Qvl QbK QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qrp Qc2 QB5 QsL QeM QeO Qlh.
Open Scope N_scope.

Import QdMK QNI QyV QdML QdMb.
 
Definition YFf:N:=186509966605924430386.
Definition Ykif:N:=108292931407104013087.
Definition Ykig:N:=6000000000000100.
Definition Yie:list(mlstring*N):=[fact "destroy_storage" YFf;fact "htab_union_into" Ykif;fact "htab_truncate" (2^48);fact "state_restore" 27073245761285128199;
fact "calculate_blob_gas_price" Ykig;fact "decode_witness_to_mpt" 8612008928130364014798].
Definition Ykih:list rng:=[(0,83);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition YfN(o:option N)n:bool:=match o with Some k=>k=?n|None=>false end.
Lemma Ygh o n:YfN o n=true ->o=Some n.
Proof. destruct o as[k|];[|discriminate];intro H;apply N.eqb_eq in H;subst k;reflexivity. Qed.
Definition Ykii:N:=1123001739358340616724.
Definition Ykij:N:=15224547099861900660579.
Definition Ykik:N:=32448573011986705955934.
Definition Ykil:N:=799777220828265598711050.
Definition Ykim:N:=96692463168492412501954300170.
Lemma Ykin:andb(andb(andb(YfN(Yke2 Yie[84;85]Ykih)Ykii) (YfN(YdJ(YaX(Ydo Yie))Ybv)Ykij)) (YfN(round_price Yie)Ykik))
(andb(YfN(YkeM Yie 2144)Ykil) (YfN(YkeM Yie(2^64))Ykim))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Yke2 Ydo YaX normal_quote_using round_price YkeM Ybv.
Lemma totals:Yke2 Yie[84;85]Ykih=Some Ykii/\YdJ(YaX(Ydo Yie))Ybv=Some Ykij/\round_price Yie=Some Ykik/\
YkeM Yie 2144=Some Ykil/\YkeM Yie(2^64)=Some Ykim.
Proof.
pose proof Ykin as H;apply andb_true_iff in H as[H H2];apply andb_true_iff in H as[H H3];apply andb_true_iff in H as[H0 H1];apply andb_true_iff in H2 as[H4 H5].
exact(conj(Ygh _ _ H0) (conj(Ygh _ _ H1) (conj(Ygh _ _ H3) (conj(Ygh _ _ H4) (Ygh _ _ H5))))).
Qed.
Lemma Yg2 {F} root(start:state 64 F)f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->Yb2 root start p n ->YbV root start(fact f n).
Proof. intros D B ps q sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.


 


 
End Qq1.

Module QY4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.

Import SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QX9 QbW Qat QaE Q8K QT QtG.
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
Import Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qc7 Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh.
Import list.
Import finite_map.
Import SourceSemantics.
Import QNI Qq1 Qgk Qfp QLC.
Open Scope N_scope.
 
Local Opaque evaluate source_work.
Section Loop.
Context {F:Type}.
Variable C:N.
Lemma Ykio root(start:state 64 F)price:Yb7 C root start YEC price ->
Yb7 C root start YP1(YI YP1+(YI YP1+price)*Yjo 120).
Proof.
intros Price s Re M H.
set(rank:=fun st:state 64 F=>1+match eval st YauF with Some(Val(Word w))=>Ywk w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(reached root start(While g YEC)s)in Re.
assert(P:Yfx C s(While g YEC) (YI(While g YEC)+(YI(While g YEC)+price)*rank s)).
{ refine(paid_rounds C root start g YEC(fun st n=>n=rank st)price Price _(rank s)s Re M H eq_refl).
intros st n v res u _ Map ->G NZ Cl Run Ok.
destruct(Ya0S _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhS(strlit "i")YEC 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(YauG(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7H(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhS(strlit "auths")YEC 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|reflexivity].
unfold rank,YauF;rewrite(Yus u _ _ _ _ 120 Same Delta),Ya9h.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold YauF in A;rewrite A;apply N.add_lt_mono_l,YauH,Room. }
change(Yfx C s(While g YEC) (YI(While g YEC)+(YI(While g YEC)+price)*Yjo 120)).
assert(Le:rank s<=Yjo 120).
{ unfold rank,Yjo;destruct(eval s _)as[[[w]| |]|];try lia;unfold Ywk;apply N.add_le_mono_l,N.Div0.div_le_mono;lia. }
intros r t k E Nt W;destruct(P r t k E Nt W)as[X Y];split;[|exact Y].
eapply N.le_trans;[exact X|apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,Le].
Qed.
End Loop.
Definition loop_mark n(p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Example loop_regions n:marked_regions(loop_mark n)Yke4=[(YP1,n)].
Proof. reflexivity. Qed.
Definition no_mark(_:prog 64):option N:=None.
Definition no_rate(_:mlstring):option N:=None.
Definition YHW m p:option N:=option_map rc(cost(known m sharp_rows)Yg4 40 p[]).
Definition Ykip C m p:option N:=paid_quote C(YHW m) (YaX m)no_rate no_mark 60 p.
Definition Ykiq C m f:option N:=if bool_decide(f=strlit "set_code")then Ykip C m(Yh guestFn_set_code)else
if bool_decide(f=strlit "increment_nonce")then Ykip C m(Yh guestFn_increment_nonce)else None.
Definition item_rate C m:option N:=paid_quote C(YHW m) (YaX m) (Ykiq C m)no_mark 60 YEC.
Definition Ykir C m:option N:=match item_rate C m with None=>None|Some n=>
paid_quote C(YHW m) (YaX m) (Ykiq C m) (loop_mark(YI YP1+(YI YP1+n)*Yjo 120))60 Yke4 end.
Local Opaque Yuj sharp_rows Yg4 Yi paid_quote.
Section Delegation.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:Yox.
Hypothesis Env:YiY root start(YaX m).
Lemma Ykis p n:YHW m p=Some n ->Yb2 root start p n.
Proof.
intro Q;unfold YHW in Q;destruct(cost _ _ _ _ _)as[o|]eqn:B;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
exact(Yajj root start Yuj Yg4 YOv Ykdz sharp_rows _ 40 _ o(YYo F)Env B).
Qed.
Lemma Ykit:forall p,marked_regions no_mark p=[].
Proof.
fix IH 1;intro p;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[marked_regions no_mark];try reflexivity;
try exact(IH p);try(rewrite(IH p1),(IH p2);reflexivity).
destruct kind as[[dst[[tag[key hd]]|]]|];[exact(IH hd)|reflexivity|reflexivity].
Qed.
Lemma no_regions p q n:List.In(q,n) (marked_regions no_mark p) ->False.
Proof. rewrite Ykit;exact(fun H=>H). Qed.
Lemma Ykiu p n:Ykip C m p=Some n ->Yb7 C root start p n.
Proof.
intro Q;unfold Ykip in Q.
assert(R:forall f ps b rt n0,FLOOKUP Yi f=Some(ps,(b,rt)) ->no_rate f=Some n0 ->Yb7 C root start b n0)by(intros ? ? ? ? ? _ Bad;discriminate Bad).
assert(N0:forall q k,List.In(q,k) (marked_regions no_mark p) ->Yb7 C root start q k)by(intros q k In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(YHW m) (YaX m)no_rate no_mark root start Ykis Env R 60%nat p n N0 Q).
Qed.
Lemma Ykiv:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "set_code"))=Some(Yh guestFn_set_code).
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "increment_nonce"))=Some(Yh guestFn_increment_nonce).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykiw f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->Ykiq C m f=Some n ->Yb7 C root start body n.
Proof.
intros D Q;unfold Ykiq in Q;destruct(bool_decide(f=strlit "set_code"))eqn:E1.
- apply bool_decide_spec in E1;subst f;pose proof Ykiv as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(Ykiu _ _ Q).
- destruct(bool_decide(f=strlit "increment_nonce"))eqn:E2;[|discriminate Q].
apply bool_decide_spec in E2;subst f;pose proof nonce_decl as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(Ykiu _ _ Q).
Qed.
Local Opaque paid_quote Yke4 YP1 YEC.
Theorem Ykix n:Ykir C m=Some n ->Yb7 C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold Ykir in Q;destruct(item_rate C m)as[k|]eqn:I;[|discriminate Q].
assert(Item:Yb7 C root start YEC k).
{ assert(N0:forall q j,List.In(q,j) (marked_regions no_mark YEC) ->Yb7 C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
unfold item_rate in I;exact(paid_quote_ok C(YHW m) (YaX m) (Ykiq C m)no_mark root start Ykis Env Ykiw 60%nat YEC k N0 I). }
set(l:=YI YP1+(YI YP1+k)*Yjo 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)Yke4) ->Yb7 C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Ykio C root start k Item). }
exact(paid_quote_ok C(YHW m) (YaX m) (Ykiq C m) (loop_mark l)root start Ykis Env Ykiw 60%nat Yke4 n N1 Q).
Qed.
End Delegation.
Definition Ykiy:N:=200000000000000000000.
Definition Ykiz:N:=2656835289917417610171770.
Lemma rate_checked:YfN(Ykir Ykiy(YkeK Yie))Ykiz=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykir YkeK.
 
End QY4.

Module QXc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.


Import QbHl QAT Qap Qh3 QvN.


Import QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq.

Import QJs Qj8 QgA Qfb Qeo QZ QFs.

Import extra.
Import panProps.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap Qh3 Qoo QdH Qa8 QCY Qe8 Qg7 QdW QJ QdP QhT Qa2 Qaz Qby Qae.
Import Qbw Qds Qip Qao QN QfU QaU QDT QcK Qgn Qab QFs QdDr QU QcH QsK Qii QdU Qig Qaw Qam QQ QaF QSv.
Import lemmas.
Import Qc2 QSv QPC Qqo QaE Qc7 Qat QbS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Section Priced.
Variable leaf:prog 64->bool.
Variable least:N.
Definition Ykj0(i:option(N*N)):bool:=match i with Some(l,_)=>least<=?l|None=>false end.
Fixpoint pays_by(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with
|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&Ykj0(erange 6 env e)
|Seq a b=>pays_by env a|| (no_return a&&pays_by(after env a)b)
|If _ a b=>pays_by env a&&pays_by env b
|Dec x _ e b=>pays_by(put env x(erange 6 env e))b
|DecCall x _ f args b=>pays_by(put env x(Y78 f(List.map(erange 6 env)args)))b
|_=>false end.


Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,YeR leaf callee p=true ->lreach root start p x ->I o x ->
evaluate(p,x)=(r,y) ->YaW r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->
Yhx root start(I o)(DecCall k sh f args q)f args.




Theorem Ykj1 p:forall env o x r y,YeR leaf callee p=true ->pays_by env p=true ->
lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+least<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[pays_by]in Pay;
lazymatch type of Pay with(if leaf ?q then _ else _)=true=>
destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[YeR]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(Yju3 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju6 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;apply orb_true_iff in Pay as[Pay|Pay].
*exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Falls&_).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
*pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
*apply andb_true_iff in Pay as(_&Pay).
pose proof(IHp2 _ x u r y B Pay Right
(YjuA p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A&B);apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.leb_le in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(Yju6 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(Y78 f(List.map(erange 6 env)args)))next)end.
{ refine(Yju3 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(Yju8 x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+least<=spendable u ev)in Drop;change(spendable v ev+least<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.

 
Variable table:mlstring->option N.
Fixpoint early(env:ranges)(p:prog 64):option N:=match YdJ table p with Some n=>Some n|None=>
if leaf p then None else match p with
|Seq a b=>YjB 1(if pays_by env a then early env a else Yp7(YdJ table a)(early(after env a)b))
|If e a b=>YjB(YI p)(YAz N.max(early env a)(early env b))
|Dec x _ e b=>YjB(YI p)(early(put env x(erange 6 env e))b)
|DecCall x _ f args b=>YjB(YI p)(Yp7(table f)(early(put env x(Y78 f(List.map(erange 6 env)args)))b))
|_=>None end end.
Hypothesis prices:@Yds F table.
Hypothesis poor:spendable start ev<least.
Lemma Ykj2(a b:N):Some a=Some b ->b=a.
Proof. congruence. Qed.
Lemma quoted p x r y n k:YdJ table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->
source_work YI p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(Ye6 table prices p n Q x r y k(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Run Nt W).
Qed.
Theorem Ykj3 p:forall env x r y n k,YeR leaf callee p=true ->early env p=Some n ->
lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YI p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Check Quote At Fit Own Run Nt W;cbn[early]in Quote;
lazymatch type of Quote with(match YdJ table ?q with _=>_ end)=_=>
destruct(YdJ table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;
lazymatch type of Quote with(if leaf ?q then _ else _)=_=>
destruct(leaf q)eqn:Hit;[discriminate Quote|];cbn[YeR]in Check;rewrite Hit in Check end;try discriminate Quote.
- lazymatch type of Quote with context[early ?e2 p]=>destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykj2 in Quote;subst n.
rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-Ybb in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(YaN YI p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j Check A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(Yju3 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju6 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?Ybb in W;
destruct(YaN YI p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(pays_by env p1)eqn:Pay.
*destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykj2 in Quote;subst n.
pose proof(IHp1 env x _ u a j A E1 Left Fit Own L Nt J);lia.
*destruct(YdJ table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykj2 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
destruct(YaN YI p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(pays_by env p1)eqn:Pay.
*exfalso;pose proof(Ykj1 p1 env start x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _ Own))as Le;lia.
*destruct(YdJ table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykj2 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h B E2 Right(YjuA p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- apply andb_true_iff in Check as(A&B).
destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(early env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykj2 in Quote;subst n.
rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-Ybb in W;
lazymatch type of Run with evaluate(?q,_)=_=>destruct(YaN YI q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j A E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j B E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with context[Yp7(table ?f)(early ?e2 p)]=>
destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykj2 in Quote;subst n.
apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?Ybb in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls start key sh f args p K)as Call;
assert(Known:exists ps,FLOOKUP Yi f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yi ?f]=>destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(YaN YI body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(YaN YI p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(Y78 f(List.map(erange 6 env)args)))next)end.
{ refine(Yju3 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(Yju8 x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h B A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Priced.
 
Theorem Ykj4 {F}least(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:
mapped h ->YH ev ->
(forall o site f args,callee f=true ->YN site f args ->
Yhx p h(YXN h ev rec o)site f args) ->
YeR Ysu callee p=true ->pays_by Ysu least env p=true ->fits env h ->
Yh4 h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+least<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(Ykj1 Ysu least p h ev callee(YXN h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(YjuB h ev rec o x y Eq).
- intros o x W;exact(YjuC h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.QhT.YdiB p h(YXN h ev rec o)(YjuB h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
 
End QXc.

Module QCa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.


Import QbHl QAT Qap Qh3 QvN.


Import QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq.

Import QJs Qj8 QgA Qfb Qeo QZ QFs.

Import extra.
Import panProps.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap Qh3 Qoo QdH Qa8 QCY Qe8 Qg7 QdW QJ QdP QhT Qa2 Qaz Qby Qae.
Import Qbw Qds Qip Qao QN QfU QaU QDT QcK Qgn Qab QFs QdDr QU QcH QsK Qii QdU Qig Qaw Qam QQ QaF QSv.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap QFs Qh3 QaU Qoo QdH QQ Qa8 QCY Qe8 Qg7 QdW Qao QJ QdP QhT QN Qa2 Qaz Qby Qae.
Import list.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC QbHl QAT Qap Qh3 QvN QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq QJs Qj8 QgA Qfb Qeo QZ QFs Qgn QbHo QbHn Qc2 QSv QPC Qqo QaE Qc7 Qat QbS QcV QXa QbU6 QSZ QXc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Section Stops.
Variable leaf:prog 64->bool.
Variable least:N.
Variable table:mlstring->option N.
Variable callee:funname->bool.
Fixpoint stops(env:ranges)(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&Ykj0 least(erange 6 env e)
|Seq a b=>stops env a|| (YeR leaf callee a&&no_return a&&stops(after env a)b)
|If _ a b=>stops env a&&stops env b
|Dec x _ e b=>stops(put env x(erange 6 env e))b
|DecCall x _ f args b=>callee f&&stops(put env x(Y78 f(List.map(erange 6 env)args)))b
|_=>false end.
Fixpoint before(env:ranges)(p:prog 64):option N:=match YdJ table p with Some n=>Some n|None=>match p with
|Seq a b=>YjB 1(if stops env a then before env a else
if YeR leaf callee a then Yp7(YdJ table a)(before(after env a)b)else None)
|If e a b=>YjB(YI p)(YAz N.max(before env a)(before env b))
|Dec x _ e b=>YjB(YI p)(before(put env x(erange 6 env e))b)
|DecCall x _ f args b=>if callee f then YjB(YI p)(Yp7(table f)(before(put env x(Y78 f(List.map(erange 6 env)args)))b))else None
|_=>None end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,YeR leaf callee p=true ->lreach root start p x ->I o x ->
evaluate(p,x)=(r,y) ->YaW r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->
Yhx root start(I o)(DecCall k sh f args q)f args.




Hypothesis prices:@Yds F table.
Hypothesis poor:spendable start ev<least.
Theorem Ykj5 p:forall env x r y,stops env p=true ->lreach root start p x ->fits env x ->I start x ->
evaluate(p,x)=(r,y) ->returning_flow r ->False.
Proof using M Fr move here bound phrase calls poor.
induction p;intros env x r y Pay At Fit Own Run Flow;cbn[stops]in Pay;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ en q u Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(Yju3 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju6 6 env x Fit e i R val Ev).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
apply orb_true_iff in Pay.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;destruct Pay as[Pay|Pay].
*exact(IHp1 env x _ u Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Pay&_);apply andb_true_iff in Pay as(_&Falls).
destruct q as[| | | |rv|? ?|?];try contradiction;exact(no_return_sound p1 Falls _ _ _ L).
+destruct Pay as[Pay|Pay].
*exact(IHp1 env x None u Pay Left Fit Own L Logic.I).
*apply andb_true_iff in Pay as(Pay&Rest);apply andb_true_iff in Pay as(A&_).
pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
exact(IHp2 _ u r y Rest Right(YjuA p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Flow).
- apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env x r y Pa On Fit Own Run Flow)|exact(IHp2 env x r y Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.leb_le in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(Yju6 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact.
pose proof(proj2(bound _ _ Own));lia.
- apply andb_true_iff in Pay as(K&Pay).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls start key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(Y78 f(List.map(erange 6 env)args)))next)end.
{ refine(Yju3 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(Yju8 x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
exact(IHp _ next q v Pay AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Flow).
Qed.
Lemma quoted p x r y n k:YdJ table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->
source_work YI p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(Ye6 table prices p n Q x r y k(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Run Nt W).
Qed.
Theorem Ykj6 p:forall env x r y n k,before env p=Some n ->
lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YI p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Quote At Fit Own Run Nt W;cbn[before]in Quote;
lazymatch type of Quote with(match YdJ table ?q with _=>_ end)=_=>
destruct(YdJ table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;
try discriminate Quote.
- lazymatch type of Quote with context[before ?e2 p]=>destruct(before e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykj2 in Quote;subst n.
rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-Ybb in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(YaN YI p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(Yju3 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju6 6 env x Fit e i R val Ev).
- rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?Ybb in W;
destruct(YaN YI p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(stops env p1)eqn:Pay.
*destruct(before env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykj2 in Quote;subst n.
pose proof(IHp1 env x _ u a j E1 Left Fit Own L Nt J);lia.
*destruct(YeR leaf callee p1)eqn:A;[|discriminate Quote].
destruct(YdJ table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(before _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykj2 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
destruct(YaN YI p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(stops env p1)eqn:Pay.
*exfalso;exact(Ykj5 p1 env x None u Pay Left Fit Own L Logic.I).
*destruct(YeR leaf callee p1)eqn:A;[|discriminate Quote].
destruct(YdJ table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(before _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykj2 in Quote;subst n.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h E2 Right(YjuA p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- destruct(before env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(before env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykj2 in Quote;subst n.
rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-Ybb in W;
lazymatch type of Run with evaluate(?q,_)=_=>destruct(YaN YI q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with(if callee ?f then _ else _)=_=>destruct(callee f)eqn:K;[|discriminate Quote]end.
lazymatch type of Quote with context[Yp7(table ?f)(before ?e2 p)]=>
destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(before e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykj2 in Quote;subst n.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?Ybb in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls start key sh f args p K)as Call;
assert(Known:exists ps,FLOOKUP Yi f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yi ?f]=>destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(YaN YI body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(YaN YI p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(Y78 f(List.map(erange 6 env)args)))next)end.
{ refine(Yju3 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(Yju8 x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Stops.

 
Definition Ykj7 f:=YtO f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key").
Definition early_table:=YaX Ykah.
Lemma early_table_sound F:@Yds F early_table.
Proof. exact(Ykam F). Qed.
Definition load_early:=Eval vm_compute in match before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.

Local Definition scratchStart:N:=2952790016.
 
Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:
List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart ->
(forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->
Yh4 h ev rec ->spendable h ev<100 ->
before Ysu 100 early_table Ykj7[] (Yh fn)=Some n ->
evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YI(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YGH)by(unfold YGH;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,Ykj7 f=true ->YN site f args ->
Yhx(Yh fn)h(YXN h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Ykj7 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjuF _ h ev rec M Fr Gap o site f args _ Here).
unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjuG _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(YwS fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjuE h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z rv kaddr C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
apply(YjuE h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(Ykj6 Ysu 100 early_table Ykj7(Yh fn)h ev(YXN h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(YjuB h ev rec o x y Eq).
- intros o x W;exact(YjuC h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QhT.YdiB(Yh fn)h(YXN h ev rec o)(YjuB h ev rec o)(proj1 M)Ykj7(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QCa.

Module QdN9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap QFs Qh3 QaU Qoo QdH QQ Qa8 QCY Qe8 Qg7 QdW Qao QJ QdP QhT QN Qa2 Qaz Qby Qae.
Import list.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC QbHl QAT Qap Qh3 QvN QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq QJs Qj8 QgA Qfb Qeo QZ QFs Qgn QbHo QbHn QSv QPC QcV QXa Qqo QaE Qc7 Qat QbS QSZ QXc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Lemma Ykj8:pays_by Ysu 100[](Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
Theorem Ykj9 {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
Yh4 h ev rec ->(forall v t,evaluate(Yh guestFn_op_sload,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
assert(Sites:forall o site f args,YMK f=true ->YN site f args ->
Yhx(Yh guestFn_op_sload)h(YXN h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold YMK in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjuF _ h ev rec M Fr Gap o site f args _ Here).
unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjuG _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(YwS guestFn_op_sload h x z site args b ls rt q kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjuE h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt q z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
destruct Ch as[->|Writers].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z rv(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
apply(YjuE h ev rec Fr Gap o x z W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(YfiK h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
apply(YjuE h ev rec Fr Gap o x z W).
-- intros k In;exact(YbG k _(@YmP F k)_(proj1(forallb_forall _ _)ProofBatch0150.QXa.warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first rv
Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z rv At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En ProofBatch0150.QXa.storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhN(set_locals ls(dec_clock x))z top rv Mx Ptr Body). }
apply(YjuD h ev rec Fr Gap o x z W).
-- exact(YfiT(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfaR(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)rv
Mx R' K Order(YcD x ev rec(proj1(proj1 W)))
(YfhX(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(YcD x ev rec(proj1(proj1 W)))H)Body). }
intros v t Run;exact(Ykj4 100 YMK(Yh guestFn_op_sload)[]h t ev rec v M Fr Sites sload_checked Ykj8(fits_none h)Live Run).
Qed.
End QdN9.

Module QdNA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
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
Import SourceSemantics.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QY QT QWS QNW Qd3 Qfb Qb3 Qvz QaJ QZ Qap QbU QaF QbM Qaj QbNG QEe Qh3 QaU QbNF Qkb Qsu QcJu QcJv QQ QbT Qab QdW QJ Qac Qag Qaa QN QG Qba Qgn Qaz Qby QcJs Qao Qa2 QhT QpP QSv QPC QdDv Qqo QaE Qc7 Qat QbS QSZ QXc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YkjA:pays_by YMN 100[]opcode=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
Theorem YkjB {F}(s h:state 64 F)ev rec kb bs lower:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YhzQ s h ev rec lower ->
qbb s ev rec h ->(forall v t,evaluate(opcode,h)=(Some(panSem.Return v),t) ->lower<=clock t ->spendable t ev+100<=spendable h ev).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live.
assert(Move:forall og x y,Yy y=Yy x ->Yjvf s ev rec og x ->Yjvf s ev rec og y).
{ intros og x y Eq(Q&Old);split;[exact(Ypa s x y ev rec Eq Q)|].
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact Old. }
assert(Leaves:forall og q,YMN q=true ->ProofBatch0063.QhT.Ywu opcode h(Yjvf s ev rec og)q).
{ intro og.
intros q Check x o z L(Q&Old)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(Ypa s x z ev rec(Yf5 _ NoCalls q Read x z o(Yc2 _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(YhzD x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Yh7x h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
rewrite(YML x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old. }
assert(Calls:forall r t,evaluate(opcode,h)=(r,t) ->lower<=clock t ->forall og site f args,YgKI f=true ->YN site f args ->
Yhx opcode h(Yjvf s ev rec og)site f args).
{ intros end_r t Run Time og.
intros site f args Check Here x body ls rt o z L(Q&Old)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKI in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(Ypa s x z ev rec Eq Q)|unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory z=memory x);exact Old].
+split.
2:{ exact(N.le_trans _ _ _(Yh7w x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply Ymc in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YVm opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
*exact(Yfz8 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
*exact(YfzM opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgKL f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z/\memory z addr=memory x addr).
{ intros addr A.
pose proof(YcD x ev rec(proj1(proj1 Q)))as Floor.
change(2952790016<=w2n rec)in Floor;change scratchStart with 2952790016 in Fit,Fits.
destruct W as[<-|[<-|W]].
- destruct(YwS guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G&Words).
split;[|apply Words;right;lia].
refine(YBZ s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)(proj1 Mx) (All _ _ At)
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
split;[|apply Words;right;lia].
refine(YBZ s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G&Words).
exact(conj(YBZ s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(YML x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old. }
intros v t Run Time.
{ refine(Ykj1 YMN 100 opcode h ev YgKI(Yjvf s ev rec)M Fr _ _ _ _ _ opcode[]h h _ t
YgKJ YkjA(lr0 _ _)_(conj Live(N.le_refl _))Run Logic.I).
- intros og x y Eq _ _;exact(Move og x y Eq).
- intros og x(Q&_);exact(conj Q(N.le_refl _)).
- intros og x(Q&Old);exact(conj(proj1(proj1(proj1(proj1 Q))))Old).
- intros og q x r0 y Ok At Own Ev Flow.
exact(YevO opcode h(Yjvf s ev rec og)(Move og)YMN YgKI(Leaves og)(Calls _ _ Run Time og)q Ok x r0 y At Own Ev Flow).
- intros og key sh f args q Ok;exact(Calls _ _ Run Time og(DecCall key sh f args q)f args Ok(conj eq_refl eq_refl)).
- intros x i L;discriminate L. }
Qed.
End QdNA.
