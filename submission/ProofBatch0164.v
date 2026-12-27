From Candidate Require Import ProofBatch0008 ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0021 ProofBatch0004 ProofBatch0014 ProofBatch0081 ProofBatch0154 ProofBatch0153 ProofBatch0009 ProofBatch0155 ProofBatch0015 ProofBatch0024 ProofBatch0018 ProofBatch0034 ProofBatch0158 ProofBatch0161 ProofBatch0163 ProofBatch0040 ProofBatch0017 ProofBatch0001 ProofBatch0005 ProofBatch0016 ProofBatch0019 ProofBatch0041 ProofBatch0035 ProofBatch0039 ProofBatch0020 ProofBatch0042 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0013 ProofBatch0022 ProofBatch0119 ProofBatch0065 ProofBatch0064 ProofBatch0152 ProofBatch0149 ProofBatch0159 ProofBatch0156 ProofBatch0006 ProofBatch0012 ProofBatch0011 ProofBatch0160 ProofBatch0083 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0023 ProofBatch0056 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0092 ProofBatch0123 ProofBatch0150 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0010 ProofBatch0059 ProofBatch0068 ProofBatch0151 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0089 ProofBatch0067 ProofBatch0030 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0052 ProofBatch0090 ProofBatch0128 ProofBatch0137 ProofBatch0120 ProofBatch0121 ProofBatch0116 ProofBatch0144 ProofBatch0047 ProofBatch0087 ProofBatch0086 ProofBatch0134 ProofBatch0044 ProofBatch0084 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0157 ProofBatch0025 ProofBatch0028 ProofBatch0038 ProofBatch0075 ProofBatch0096 ProofBatch0060 ProofBatch0127 ProofBatch0102 ProofBatch0069 ProofBatch0046 ProofBatch0053 ProofBatch0055 ProofBatch0043 ProofBatch0098 ProofBatch0125 ProofBatch0110 ProofBatch0124 ProofBatch0062 ProofBatch0079 ProofBatch0109 ProofBatch0103 ProofBatch0072 ProofBatch0094 ProofBatch0106 ProofBatch0074 ProofBatch0070 ProofBatch0078 ProofBatch0130 ProofBatch0148 ProofBatch0076 ProofBatch0085 ProofBatch0129 ProofBatch0114 ProofBatch0118 ProofBatch0133 ProofBatch0051 ProofBatch0073 ProofBatch0029 ProofBatch0135 ProofBatch0101 ProofBatch0033 ProofBatch0107 ProofBatch0071 ProofBatch0049 ProofBatch0050 ProofBatch0031 ProofBatch0032 ProofBatch0139 ProofBatch0136 ProofBatch0145 ProofBatch0117 ProofBatch0111 ProofBatch0112 ProofBatch0140 ProofBatch0104.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia List Relations ZArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.

Module QbZX.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Lemma res_other {F} (s:state 64 F) y o x:x<>y ->FLOOKUP (res_var (locals s) (y,o)) x=FLOOKUP (locals s) x.
Proof. intro D;destruct o;cbn [res_var];[rewrite FLOOKUP_UPDATE|rewrite finite_map.DOMSUB_FLOOKUP_THM];destruct(decide _);first[congruence|reflexivity]. Qed.
Lemma set_same {F} (s:state 64 F) y v:FLOOKUP (locals (set_kvar Local y v s)) y=Some v.
Proof. change(set_kvar Local y v s)with(set_var y v s);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma set_other {F} (s:state 64 F) y v x:x<>y ->FLOOKUP (locals (set_kvar Local y v s)) x=FLOOKUP (locals s) x.
Proof. intro D;change(set_kvar Local y v s)with(set_var y v s);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma le_cost_eq c n k:k=n ->le_cost c k (addc c n).
Proof. intros ->;apply le_cost_base. Qed.
Section Sound.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Hypothesis Gs:forall f,@spec_ok F f (G f).
Lemma called_spec s f (vs:list (panSem.v 64)) body ls rt r t k:mapped s ->lookup_code (code s) f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls (dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work statement_steps body (set_locals ls (dec_clock s))=Some k ->
(exists ps,FLOOKUP guest_table f=Some (ps,(body,rt))) /\(forall n,fst (G f)=Some n ->k<=n) /\(forall z v,snd (G f)=Some z ->r=Some (panSem.Return v) ->zeroish v ->k<=z).
Proof.
intros M L E Nt W;rewrite(proj1 M) in L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f)as[[ps [b sh]]|] eqn:D;[|discriminate L];destruct(andb _ _) eqn:Cc;[|discriminate L];injection L as <- <- <-.
apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh.
split;[exists ps;reflexivity|].
refine(Gs f ps b sh D vs (set_locals _ (dec_clock s)) r t k M eq_refl _ E Nt W).
clear -Sh;induction Sh;constructor;assumption.
Qed.
Section Loop.
Variable q:prog 64.
Variable e:exp 64.
Variable W:zenv ->cost ->option (list (zenv*cost)).
Hypothesis Ws:forall l c out s r t k,W l c=Some out ->mapped s ->holds l s ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps q s=Some k ->concl B c out r t k.
Hypothesis St:stable J W e=true.
Lemma while_split s r t k:evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (While e q) s=Some k ->
(exists v,eval s e=Some v /\forall w,v<>ValWord w) \/eval s e=None \/exists w,eval s e=Some (ValWord w) /\
((w=n2w 0 /\r=None /\t=s /\k=statement_steps (While e q)) \/
(w<>n2w 0 /\clock s<>0 /\exists o u j,evaluate(q,dec_clock s)=(o,u) /\source_work statement_steps q (dec_clock s)=Some j /\o<>Some TimeOut /\
((repeats_loop o=true /\exists h,evaluate(While e q,u)=(r,t) /\source_work statement_steps (While e q) u=Some h /\k=statement_steps (While e q)+(j+h) /\clock u<clock s) \/
(repeats_loop o=false /\(o=Some panSem.Break \/r=o) /\t=u /\k=statement_steps (While e q)+j)))).
Proof.
intros E Nt Wk;rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;unfold enters_loop in Wk.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:Ev;[|right;left;reflexivity].
destruct v as[[w]| |];[|left;eexists;split;[reflexivity|intros w X;discriminate X]..].
right;right;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb andb] in *.
- left;apply bool_decide_spec in Z;injection Wk as <-;injection E as <- <-;split;[exact Z|split;[reflexivity|split;[reflexivity|lia]]].
- right;split;[intro X;pose proof(proj2 (bool_decide_spec (w=n2w 0)) X);congruence|].
destruct(N.eqb_spec (clock s) 0)as[C0|C0];cbn [negb] in *;[injection E as <- _;contradiction|split;[exact C0|]].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(q,dec_clock s))as[o u] eqn:Q.
rewrite <-?source_work_unfold in Wk.
destruct(source_work_total statement_steps q (dec_clock s))as[j Jq];rewrite Jq in Wk.
assert(Good:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
exists o,u,j;split;[reflexivity|split;[exact Jq|split;[exact Good|]]].
assert(Ck:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ Q)as Lk;cbn in Lk;lia).
destruct o as[[]|];cbn [repeats_loop] in *;
first[left;split;[reflexivity|];destruct(source_work_total statement_steps (While e q) u)as[h Hh];
exists h;split;[exact E|split;[exact Hh|split;[|exact Ck]]];
change(source_work statement_steps (While e q) u)with(source_work statement_steps (While e q) u) in Wk;rewrite Hh in Wk;injection Wk as <-;lia
|right;split;[reflexivity|];injection E as <- <-;split;[first[left;reflexivity|right;reflexivity]|split;[reflexivity|injection Wk as <-;lia]]].
Qed.
Lemma steady n:forall s r t,clock s<n ->mapped s ->(exists j,List.In j J /\holds j s) ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->
concl B None (jexits J e) r t 0.
Proof.
induction n as [|n IH] using N.peano_ind;[intros;lia|];intros s r t Ck M (j & Ij & H) E Nt.
destruct(source_work_total statement_steps (While e q) s)as[k Wk].
pose proof(proj1(List.forallb_forall _ _) St j Ij)as Sj;cbv beta in Sj.
destruct(while_split s r t k E Nt Wk)as[(v & Ev & Nw)|[Ev|(w & Ev & [(-> & -> & -> & _)|(Nz & C0 & o & u & h & Q & Wq & No & Rest)])]].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as <- <-;exact I..].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Ev in E;injection E as <- <-;exact I.
- cbn [concl];exists(rf e false j,None);split;[|split;[exact(rf_ok j s e _ H Ev)|exact I]].
unfold jexits;apply List.in_map_iff;exists j;split;[reflexivity|apply List.filter_In;split;[exact Ij|]].
destruct(gk e j)as[[]|] eqn:Gk;try reflexivity;pose proof(gk_ok j s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
- pose proof(rf_ok j s e w H Ev)as Hr;assert(Bw:negb (bool_decide (w=n2w 0))=true) by(destruct(bool_decide(w=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds (rf e true j) (dec_clock s)) by(exact(holds_locals _ s (dec_clock s) eq_refl Hr)).
assert(Ps:exists ps,W (rf e true j) None=Some ps /\List.forallb (fun b=>inJ J (fst b)) ps=true).
{ destruct(gk e j)as[[]|] eqn:Gk;[|pose proof(gk_ok j s e _ _ H Ev Gk);congruence|];(destruct(W (rf e true j) None)as[ps|];[exists ps;split;[reflexivity|exact Sj]|discriminate Sj]). }
destruct Ps as(ps & Wp & In0).
pose proof(Ws _ _ _ (dec_clock s) o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp & h2 & E2 & _ & _ & Ck2)|(Rp & Ro & -> & _)].
+ destruct o as[[]|];try discriminate Rp;cbn [concl] in C;[destruct C|].
destruct C as(a & Ia & Ha & _).
refine(IH u r t ltac:(lia) (mapped_preserved _ _ _ _ Q (M:mapped (dec_clock s))) (inJ_ok J _ _ Ha (proj1(List.forallb_forall _ _) In0 a Ia)) E2 Nt).
+ destruct o as[[]|];try discriminate Rp;cbn [concl] in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn [concl];try exact I.
intro Z;destruct(C Z)as(x & X & _);discriminate X.
Qed.
Lemma unroll_ok n:forall l c out s r t k,unroll J W e (statement_steps (While e q)) n l c=Some out ->mapped s ->holds l s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (While e q) s=Some k ->concl B c out r t k.
Proof.
induction n as [|n IH];intros l c out s r t k U M H E Nt Wk;[discriminate U|cbn [unroll] in U].
destruct(while_split s r t k E Nt Wk)as[(v & Ev & Nw)|[Ev|(w & Ev & [(-> & -> & -> & ->)|(Nz & C0 & o & u & h & Q & Wq & No & Rest)])]].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as <- <-;exact I..].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Ev in E;injection E as <- <-;exact I.
- cbn [concl];exists(rf e false l,addc c (statement_steps (While e q)));split;[|split;[exact(rf_ok l s e _ H Ev)|apply le_cost_base]].
destruct(gk e l)as[[]|] eqn:Gk.
+ pose proof(gk_ok l s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
+ injection U as <-;left;reflexivity.
+ destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|];[|discriminate U];injection U as <-;left;reflexivity.
- pose proof(rf_ok l s e w H Ev)as Hr;assert(Bw:negb (bool_decide (w=n2w 0))=true) by(destruct(bool_decide(w=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds (rf e true l) (dec_clock s)) by(exact(holds_locals _ s (dec_clock s) eq_refl Hr)).
assert(Ps:exists ps xs,W (rf e true l) (addc c (statement_steps (While e q)))=Some ps /\every (fun b=>if inJ J (fst b) then Some (jexits J e) else unroll J W e (statement_steps (While e q)) n (fst b) (snd b)) ps=Some xs /\forall a,List.In a xs ->List.In a out).
{ destruct(gk e l)as[[]|] eqn:Gk;[|pose proof(gk_ok l s e _ _ H Ev Gk);congruence|];(destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|] eqn:Ex;[|discriminate U];injection U as <-;exists ps,xs;split;[reflexivity|split;[exact Ex|intros a Ia;first[exact Ia|right;exact Ia]]]). }
destruct Ps as(ps & xs & Wp & Ex & Sub).
pose proof(Ws _ _ _ (dec_clock s) o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp & h2 & E2 & W2 & -> & Ck2)|(Rp & Ro & -> & ->)].
+ apply concl_add.
destruct o as[[]|];try discriminate Rp;cbn [concl] in C;[destruct C|].
destruct C as(a & Ia & Ha & La);destruct(every_in _ _ _ Ex a Ia)as(oo & Go & Sb).
pose proof(mapped_preserved _ _ _ _ Q (M:mapped (dec_clock s)))as Mu.
refine(concl_sub B _ oo out r t _ (fun b Ib=>Sub b (Sb b Ib)) _).
refine(concl_after B _ (snd a) h h2 oo r t La _).
destruct(inJ J (fst a)) eqn:Ij.
* injection Go as <-;pose proof(steady (clock u+1) u r t ltac:(lia) Mu (inJ_ok J _ _ Ha Ij) E2 Nt)as Sd.
destruct r as[[]|];cbn [concl] in Sd |-*;try exact Sd.
-- intro Z;destruct(Sd Z)as(x & X & _);discriminate X.
-- destruct Sd as(b & Ib & Hb & _);exists b;split;[exact Ib|split;[exact Hb|]].
unfold jexits in Ib;apply List.in_map_iff in Ib as(j & <- & _);exact I.
* exact(IH _ _ _ u r t h2 Go Mu Ha E2 Nt W2).
+ apply concl_add;destruct o as[[]|];try discriminate Rp;cbn [concl] in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn [concl];try exact I.
exact C.
Qed.
End Loop.
Theorem zw_ok fuel:forall p l c out s r t k,zw G J B fuel l c p=Some out ->mapped s ->holds l s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
concl B c out r t k.
Proof.
induction fuel as [|fuel IH];intros p l c out s r t k Q M H E Nt Wk;[discriminate Q|cbn [zw] in Q].
destruct p as [|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- injection Q as <-;rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <- <-;injection Wk as <-.
exists(l,addc c (statement_steps panLang.Skip));split;[left;reflexivity|split;[exact H|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p)as[ps|] eqn:Qp;[|discriminate Q];cbn [option_map] in Q;injection Q as <-.
rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:Ev;[|injection E as <- <-;exact I].
destruct(bool_decide _)eqn:Bs;[|injection E as <- <-;exact I].
rewrite <-?source_work_unfold in Wk.
change(set_locals (locals s |+ (y,v)) s)with(set_var y v s)in *.
destruct(evaluate(p,set_var y v s))as[o z]eqn:Bd;injection E as <- <-.
destruct(source_work_total statement_steps p(set_var y v s))as[j Jq];rewrite Jq in Wk;injection Wk as <-.
apply concl_add.
assert(H2:holds (killx y l) (set_var y v s)).
{ apply(holds_kill l s);[exact H|intros x Dx;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]. }
assert(H3:holds (match ef l e with Some f=>((y,None),f)::killx y l|None=>killx y l end) (set_var y v s)).
{ destruct(ef l e)as[f|] eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;cbn [kexp eval set_var set_locals locals] in U;rewrite FLOOKUP_UPDATE in U;destruct(decide _);[|congruence];injection U as <-;exact(ef_ok l s e f v H Fe Ev)]. }
pose proof(IH p _ _ _ (set_var y v s) o z j Qp M H3 Bd Nt Jq)as C.
destruct o as[[]|];cbn [concl] in C |-*;try exact C.
destruct C as(a & Ia & Ha & La);exists(killx y (fst a),snd a);split;[apply List.in_map_iff;exists a;split;[reflexivity|exact Ia]|split;[|exact La]].
apply(holds_kill (fst a) z);[exact Ha|intros x Dx;exact(res_other _ y _ x Dx)].
- destruct vk;injection Q as <-;rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
(destruct(eval s e)as[v|] eqn:Ev;[|injection E as <- <-;exact I]);(destruct(is_valid_value _ _ _ _);[|injection E as <- <-;exact I]);injection E as <- <-;injection Wk as <-;
(eexists;split;[left;reflexivity|split;[|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]]);cbn [fst].
+ assert(H2:holds (killx y l) (set_kvar Local y v s)).
{ apply(holds_kill l s);[exact H|intros x Dx;exact(set_other s y v x Dx)]. }
destruct(ef l e)as[f|] eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;change(FLOOKUP (locals (set_kvar Local y v s)) y=Some u) in U;rewrite set_same in U;injection U as <-;exact(ef_ok l s e f v H Fe Ev)].
+ apply(holds_locals _ s);[reflexivity|exact H].
- injection Q as <-;rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;injection Wk as <-.
assert(R:r=None \/r=Some panSem.Error).
{ clear -E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as <- _;auto. }
destruct R as[->| ->];[|exact I].
destruct(stored_ok l s t d e M H E)as(_ & Hs);eexists;split;[left;reflexivity|split;[exact Hs|apply le_cost_eq;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p1)as[ps|] eqn:Q1;[|discriminate Q].
rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:L1;rewrite <-?source_work_unfold in Wk;destruct(source_work_total statement_steps p1 s)as[j Jq];rewrite Jq in Wk.
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(IH p1 _ _ _ s o u j Q1 M H L1 No Jq)as C.
destruct o as[o|].
+ injection E as <- <-;injection Wk as Kk;assert(Xk:statement_steps (Seq p1 p2)+(j)=k) by exact Kk;rewrite <-Xk;clear Xk Kk;apply concl_add;destruct o;cbn [concl] in C |-*;try exact C;destruct C.
+ destruct(source_work_total statement_steps p2 u)as[h Hw];rewrite Hw in Wk;injection Wk as Kk;assert(Xk:statement_steps (Seq p1 p2)+(j+h)=k) by exact Kk;rewrite <-Xk;clear Xk Kk;apply concl_add.
destruct C as(a & Ia & Ha & La);destruct(every_in _ _ _ Q a Ia)as(oo & Go & Sb).
refine(concl_sub B _ oo out r t _ Sb (concl_after B _ (snd a) j h oo r t La _)).
exact(IH p2 _ _ _ u r t h Go (mapped_preserved _ _ _ _ L1 M) Ha E Nt Hw).
- rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[[[w]| |]|] eqn:Ev;try solve[injection E as <- <-;exact I].
rewrite <-?source_work_unfold in Wk.
pose proof(rf_ok l s e w H Ev)as Hr;pose proof(gk_ok l s e w)as Gk.
destruct(bool_decide(w=n2w 0));cbn [negb] in *.
+ destruct(source_work_total statement_steps p2 s)as[j Jq];rewrite Jq in Wk;injection Wk as <-;apply concl_add.
destruct(gk e l)as[[]|];[pose proof(Gk true H Ev eq_refl)as X;discriminate X|exact(IH p2 _ _ _ s r t j Q M Hr E Nt Jq)|].
destruct(zw _ _ _ _ _ _ p1)as[x|];[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|] eqn:Q2;[|discriminate Q];injection Q as <-.
exact(concl_sub B _ z _ r t j (fun a Ia=>List.in_or_app _ _ _ (or_intror Ia)) (IH p2 _ _ _ s r t j Q2 M Hr E Nt Jq)).
+ destruct(source_work_total statement_steps p1 s)as[j Jq];rewrite Jq in Wk;injection Wk as <-;apply concl_add.
destruct(gk e l)as[[]|];[exact(IH p1 _ _ _ s r t j Q M Hr E Nt Jq)|pose proof(Gk false H Ev eq_refl)as X;discriminate X|].
destruct(zw _ _ _ _ _ _ p1)as[x|] eqn:Q1;[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|];[|discriminate Q];injection Q as <-.
exact(concl_sub B _ x _ r t j (fun a Ia=>List.in_or_app _ _ _ (or_introl Ia)) (IH p1 _ _ _ s r t j Q1 M Hr E Nt Jq)).
- destruct(stable _ _ _) eqn:Sb;[|discriminate Q].
exact(unroll_ok p e (fun l0 c0=>zw G J B fuel l0 c0 p) (fun l0 c0 out0 s0 r0 t0 k0 Q0=>IH p l0 c0 out0 s0 r0 t0 k0 Q0) Sb 5%nat l c out s r t k Q M H E Nt Wk).
- assert(Kd:exists tgt,kind=Some tgt) by(destruct kind;[eauto|discriminate Q]);destruct Kd as([dst hd] & ->).
rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;unfold call_work in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;exact I].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;exact I].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j Jq];rewrite Jq in Wk.
destruct(called_spec s f vs body ls rt o z j M L Bd Good Jq)as((ps & D) & Fl & Ze).
pose proof(mapped_preserved _ _ _ _ Bd (M:mapped (set_locals ls (dec_clock s))))as Mz.
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;
try solve [injection E as <- <-;exact I].
+ assert(Wk':k=statement_steps(panLang.Call (Some (dst,hd)) f args)+j)by(destruct hd as[[? [? ?]]|];injection Wk as <-;lia);subst k;clear Wk.
destruct(negb _) eqn:Rt in E;[injection E as <- <-;exact I|].
apply negb_false_iff in Rt;apply bool_decide_spec in Rt.
destruct dst as[[[] key]|].
* destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|exact I].
rewrite D in Q.
assert(P:concl B (addc c (statement_steps(panLang.Call (Some (Some (Local,key),hd)) f args))) (posts (G f) rt key l (addc c (statement_steps(panLang.Call (Some (Some (Local,key),hd)) f args)))) None (set_kvar Local key v (set_locals (locals s) z)) j).
{ cbn [concl];refine(posts_ok G f rt key l _ s _ v j H Rt _ _ Fl (fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;exact(set_other (set_locals (locals s) z) key v x Dx).
- exact(set_same (set_locals (locals s) z) key v). }
apply concl_add;destruct hd as[[tag [err hh]]|].
-- destruct(zw _ _ _ _ _ _ hh)as[xs|];[|discriminate Q];injection Q as <-;exact(concl_sub B _ _ _ None _ j (fun a Ia=>List.in_or_app _ _ _ (or_introl Ia)) P).
-- injection Q as <-;exact P.
* discriminate Q.
* destruct hd as[|];[discriminate Q|];injection Q as <-;injection E as <- <-;apply concl_add;eexists;split;[left;reflexivity|split;[apply(holds_locals _ s);[reflexivity|exact H]|]];cbn [snd].
destruct c as[x|];[|exact I];destruct(fst (G f))as[n|] eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
+ destruct hd as[[tag [err hh]]|];[|injection E as <- <-;exact I].
destruct dst as[[[|] key]|];[|discriminate Q|discriminate Q];rewrite D in Q.
destruct(zw _ _ _ _ _ _ hh)as[xs|] eqn:Qh;[|discriminate Q];injection Q as <-.
destruct(bool_decide(eid=tag)) eqn:Tg;[|injection E as <- <-;exact I].
destruct(FLOOKUP(eshapes s)eid) as [shape|] eqn:Sh;[|injection E as <- <-;exact I].
destruct(_ && _)%bool eqn:Hv in E;rewrite Hv in Wk;[|injection E as <- <-;exact I].
rewrite <-?source_work_unfold in Wk.
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct (source_work_total statement_steps hh en) as [h Hw];
change(source_work statement_steps hh en)with(source_work statement_steps hh en)in Wk;rewrite Hw in Wk;injection Wk as <-;apply concl_add.
refine(concl_sub B _ xs _ r t _ (fun a Ia=>List.in_or_app _ _ _ (or_intror Ia)) _).
refine(concl_after B _ (addo (addc c (statement_steps(panLang.Call (Some (Some (Local,key),Some (tag,(err,hh)))) f args))) (fst (G f))) j h xs r t _ _).
* destruct c as[x|];[|exact I];destruct(fst (G f))as[n|] eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
* refine(IH hh _ _ _ en r t h Qh Mz _ E Nt Hw).
apply(holds_kill l s);[exact H|intros x Dx;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- destruct(every _ _)as[ps|] eqn:Ex;[|discriminate Q];injection Q as <-.
rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;unfold call_work in Wk;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;exact I].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;exact I].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j Jq];rewrite Jq in Wk.
destruct(called_spec s f vs body ls rt o z j M L Bd Good Jq)as(_ & Fl & Ze).
pose proof(mapped_preserved _ _ _ _ Bd (M:mapped (set_locals ls (dec_clock s))))as Mz.
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;
try solve [injection E as <- <-;exact I].
destruct (andb _ _) eqn:Sh;[|injection E as <- <-;exact I].
apply Bool.andb_true_iff in Sh as [S1 _];apply bool_decide_spec in S1.
lazymatch type of Wk with context [source_work _ p ?entry]=>set(en:=entry) in * end.
destruct (source_work_total statement_steps p en) as [h Hw];rewrite Hw in Wk;injection Wk as <-;apply concl_add.
destruct (evaluate(p,en)) as [o2 yy] eqn:Qe;injection E as <- <-.
assert(P:exists a,List.In a (posts (G f) sh y l (addc c (statement_steps(DecCall y sh f args p)))) /\holds (fst a) en /\le_cost (addc c (statement_steps(DecCall y sh f args p))) j (snd a)).
{ refine(posts_ok G f sh y l _ s en v j H S1 _ _ Fl (fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct P as(a & Ia & Ha & La);destruct(every_in _ _ _ Ex a Ia)as(oo & Go & Sb).
pose proof(concl_after B _ (snd a) j h oo o2 yy La (IH p _ _ _ en o2 yy h Go Mz Ha Qe Nt Hw))as C.
destruct o2 as[[]|];cbn [concl] in C |-*;try exact C.
destruct C as(b & Ib & Hb & Lb);exists(killx y (fst b),snd b);split;[apply List.in_map_iff;exists b;split;[reflexivity|exact(Sb b Ib)]|split;[|exact Lb]].
apply(holds_kill (fst b) yy);[exact Hb|intros x Dx;exact(res_other _ y _ x Dx)].
- injection Q as <-;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as <- _;exact I.
- destruct(orb _ _) eqn:Ok;[|discriminate Q];injection Q as <-;rewrite source_work_unfold in Wk;cbn [work_layer] in Wk;injection Wk as <-;try rewrite N.add_0_r.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[v|] eqn:Ev;[|injection E as <- <-;exact I].
destruct(_ <=? _) in E;injection E as <- <-;[|exact I];cbn [concl];intro Z;apply orb_true_iff in Ok as [Ok|Ok];[destruct(rnz_ok l s e v H Ok Ev Z)|].
destruct c as[x|];[|discriminate Ok];cbn in Ok;apply N.leb_le in Ok;exists x;split;[reflexivity|exact Ok].
Qed.
End Sound.
End QbZX.

Module Qc6i.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import Qa5h Qbn6 QbqU QbZX.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition entry_facts (ps:list (varname*shape)):zenv:=List.map (fun p=>((fst p,None),Wd)) ps.
Definition all_words (ps:list (varname*shape)):bool:=List.forallb (fun p=>match snd p with One=>true|_=>false end) ps.
Definition flat_spec:mlstring ->spec:=let m:=fst fixed in fun f=>(normal_lookup m f,None).
Definition put_spec f z (G:mlstring ->spec):mlstring ->spec:=fun g=>if name_eqb g f then (None,Some z) else G g.
Definition walked G J B f:bool:=match FLOOKUP guest_table f with Some (ps,(b,_))=>andb (all_words ps) (match zw G J B 100 (entry_facts ps) (Some 0) b with Some _=>true|None=>false end)|None=>false end.
Definition zstep:N:=161800000000000.
Definition zbody:N:=161800000100000.
Definition zmpt:N:=161800000200000.
Definition znode:N:=161800000300000.
Definition G1:=put_spec (strlit "_decode_step") zstep flat_spec.
Definition G2:=put_spec (strlit "_decode_witness_node_body") zbody G1.
Definition G3:=put_spec (strlit "_decode_witness_node_mpt") zmpt G2.
Definition mode_is c:key*fact:=((strlit "mode",None),K (n2w c)).
Definition loop_cut:list zenv:=List.app (List.map (fun c=>[((strlit "top",None),NZ);((strlit "go",None),NZ);mode_is c]) [0;1;2]) [[((strlit "result",None),NZ);mode_is 0]].
Eval vm_compute in (normal_lookup (fst fixed) (strlit "rlp_decode_fully"),normal_lookup (fst fixed) (strlit "scratch_release"),normal_lookup (fst fixed) (strlit "mpt_fail"),normal_lookup (fst fixed) (strlit "scratch_mark")).
Lemma step_checked:walked flat_spec [] zstep (strlit "_decode_step")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma body_checked:walked G1 loop_cut zbody (strlit "_decode_witness_node_body")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma mpt_checked:walked G2 [] zmpt (strlit "_decode_witness_node_mpt")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma node_checked:walked G3 [] znode (strlit "_decode_witness_node")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate guest_table source_work fixed zw.
Section Specs.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma zip_value ns:forall (vs:list (panSem.v 64)) (m:finite_map.fmap mlstring (panSem.v 64)) x v,FLOOKUP (m |++ ZIP (ns,vs)) x=Some v ->List.In v vs \/FLOOKUP m x=Some v.
Proof.
induction ns as [|n ns IH];intros vs m x v Q;[destruct vs;right;exact Q|].
destruct vs as [|w vs];[right;exact Q|].
change(FLOOKUP ((m |+ (n,w)) |++ ZIP (ns,vs)) x=Some v)in Q.
destruct(IH _ _ _ _ Q)as[I0|L];[left;right;exact I0|rewrite FLOOKUP_UPDATE in L;destruct(decide _);[injection L as ->;left;left;reflexivity|right;exact L]].
Qed.
Lemma entry_holds ps (vs:list (panSem.v 64)) s:locals s=FEMPTY |++ ZIP (List.map fst ps,vs) ->List.Forall2 (fun p v=>snd p=shape_of v) ps vs ->all_words ps=true ->holds (entry_facts ps) s.
Proof.
intros L Sh W k f v I0 E;unfold entry_facts in I0;apply List.in_map_iff in I0 as([x sh] & [= <- <-] & _).
cbn [kexp eval] in E;rewrite L in E.
destruct(zip_value _ _ _ _ _ E)as[Iv|Bad];[|rewrite FLOOKUP_EMPTY in Bad;discriminate Bad].
assert(One0:shape_of v=One).
{ clear -Sh W Iv;unfold all_words in W;induction Sh as [|p w ps vs P _ IH];[destruct Iv|].
cbn [List.forallb] in W;apply andb_true_iff in W as [W1 W2];destruct Iv as[->|Iv];[rewrite <-P;destruct(snd p);[reflexivity|discriminate W1..]|exact(IH W2 Iv)]. }
destruct v as[[w]| |];try discriminate One0;exists w;reflexivity.
Qed.
Lemma flat_ok f:@spec_ok F f (flat_spec f).
Proof.
intros ps body rt D vs s r t k M _ _ E Nt W;split;[|intros z v Q;discriminate Q].
intros n Q;unfold flat_spec in Q;cbn [fst] in Q;exact(proj1(fixed_good F) f _ _ _ _ D Q s r t k M E Nt W).
Qed.
Lemma walked_ok G J B f:(forall g,@spec_ok F g (G g)) ->walked G J B f=true ->@spec_ok F f (None,Some B).
Proof.
intros Gs Q ps body rt D vs s r t k M L Sh E Nt W;split;[intros n X;discriminate X|].
intros z v [= <-] -> Z;unfold walked in Q;rewrite D in Q;apply andb_true_iff in Q as [Wo Q].
destruct(zw _ _ _ _ _ _ body)as[out|] eqn:Zw;[|discriminate Q].
destruct(zw_ok G J B Gs 100%nat body _ _ _ s _ t k Zw M (entry_holds ps vs s L Sh Wo) E Nt W Z)as(x & [= <-] & Le);exact Le.
Qed.
Lemma put_ok f z G:(forall g,@spec_ok F g (G g)) ->@spec_ok F f (None,Some z) ->forall g,@spec_ok F g (put_spec f z G g).
Proof. intros Gs S0 g;unfold put_spec;destruct(name_eqb_spec g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g (G1 g).
Proof. exact(put_ok _ _ _ flat_ok (walked_ok _ _ _ _ flat_ok step_checked)). Qed.
Lemma G2_ok:forall g,@spec_ok F g (G2 g).
Proof. exact(put_ok _ _ _ G1_ok (walked_ok _ _ _ _ G1_ok body_checked)). Qed.
Lemma G3_ok:forall g,@spec_ok F g (G3 g).
Proof. exact(put_ok _ _ _ G2_ok (walked_ok _ _ _ _ G2_ok mpt_checked)). Qed.
Theorem node_zero:@spec_ok F (strlit "_decode_witness_node") (None,Some znode).
Proof. exact(walked_ok _ _ _ _ G3_ok node_checked). Qed.
End Specs.
End Qc6i.

Module Qc6j.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Import words.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.

Import Qaie Qhx QrR Qq0 QagP.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.

Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import Qayo.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition none_called (f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb (fun g=>name_eqb f g) names.
Fixpoint quiet (p:prog 64):bool:=match p with
| Seq a b|If _ a b=>quiet a && quiet b
| While _ a|Dec _ _ _ a=>quiet a
| DecCall _ _ f _ a=>listed f && quiet a
| panLang.Call (Some (_,Some (_,(_,h)))) f _=>listed f && quiet h
| panLang.Call _ f _=>listed f
| panLang.Break|panLang.Continue=>true
| _=>QaKm.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees (p:prog 64):list mlstring:=match p with
| Seq a b|If _ a b=>List.app (callees a) (callees b)
| While _ a|Dec _ _ _ a=>callees a
| DecCall _ _ f _ a=>f::callees a
| panLang.Call (Some (_,Some (_,(_,h)))) f _=>f::callees h
| panLang.Call _ f _=>[f]
| _=>[] end.
Fixpoint gather n (seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with []=>seen|f::r=>if listed seen f then gather n seen r else
gather n (f::seen) (match FLOOKUP guest_table f with Some (_,(b,_))=>List.app (callees b) r|None=>r end) end end.
Definition quiet_of:=gather 2000 [] [strlit "_decode_witness_node"].
Definition quiet_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter (fun f=>match FLOOKUP guest_table f with Some (_,(b,_))=>negb (quiet quiet_names b)|None=>true end) quiet_names.
Eval vm_compute in (List.length quiet_names,loud).
Lemma quiet_checked:List.forallb (fun f=>match FLOOKUP guest_table f with Some (_,(b,_))=>quiet quiet_names b|None=>true end) quiet_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma node_listed:listed quiet_names (strlit "_decode_witness_node")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table quiet_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed quiet_names f=true ->FLOOKUP guest_table f=Some (ps,(b,sh)) ->quiet quiet_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as (g & Ig & Q);destruct(name_eqb_spec f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _) quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f (vs:list (panSem.v 64)) b ls rt:listed quiet_names f=true ->lookup_code guest_table f vs=Some (b,(ls,rt)) ->quiet quiet_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP guest_table f)as[[ps[q sh]]|] eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as <- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaKm.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some (Exception evm_tag v),t).
Proof. intros Q M;refine(@QaKm.avoids_exception_sound evm_tag none_called _ F p Q s t v (proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet quiet_names p=true ->evaluate(p,s)=(Some (Exception evm_tag v),t) ->False.
Proof.
induction n as [n IHn] using (well_founded_induction N.lt_wf_0);intro p;induction p as [|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;
try solve[rewrite evaluate_eqn in E;cbn [evaluate_body] in E;discriminate E];
try solve[exact(leaf_quiet _ s t w Q M E)];cbn [quiet] in Q.
-   rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u] eqn:R;injection E as -> _;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|] u] eqn:R.
+ injection E as -> _;exact(IHp1 _ _ _ Ck M A R).
+ pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (mapped_preserved _ _ _ _ R M) B E).
-   apply andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (dec_clock s))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some (Exception evm_tag w),t) ->False) by(intro X;exact(IHn (clock u) ltac:(lia) (While e p) u t w ltac:(lia) Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> -> _;exact(IHn (clock s-1) ltac:(lia) p (dec_clock s) u w (N.le_refl _) M Q R).
-  
assert(Lf:listed quiet_names f=true) by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M) in E;destruct(lookup_code _ _ _)as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (set_locals ls (dec_clock s)))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (set_locals ls (dec_clock s))))as Mu.
pose proof(fun x y z=>IHn (clock s-1) ltac:(lia) b (set_locals ls (dec_clock s)) x y z M (looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct o as[[[[k x]|] h]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
+ destruct o as[[d [[tag [x h]]|]]|].
* destruct(bool_decide(_=tag)) eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
apply andb_true_iff in Q as [_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn (clock u) ltac:(lia) h en t w (N.le_refl _) Mu Qh E) end.
-- injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
* injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
* injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
-   apply andb_true_iff in Q as [Lf Qp];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M) in E;destruct(lookup_code _ _ _)as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (set_locals ls (dec_clock s)))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (set_locals ls (dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+ destruct(andb _ _) in E;[|discriminate E];destruct(evaluate(p,_))as[r z] eqn:T;injection E as -> _;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn [set_var set_locals clock];lia.
+ injection E as -> -> _;exact(IHn (clock s-1) ltac:(lia) b (set_locals ls (dec_clock s)) u _ (N.le_refl _) M (looked _ _ _ _ _ Lf L) R).
Qed.
Theorem called_quiet f ps b sh s t v:listed quiet_names f=true ->FLOOKUP guest_table f=Some (ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some (Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok (clock s) b s t v (N.le_refl _) M (listed_quiet _ _ _ _ L D) E). Qed.
End Sound.
End Qc6j.

Module QcIJ.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import Qa5h Qbn6 QbqU QbZX.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.

Import Qaie Qhx QrR Qq0 QagP.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import Qc6i QbeS.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition to_name:=strlit "decode_witness_to_mpt".
Definition node_name:=strlit "_decode_witness_node".
Definition to_body:=function_body guestFn_decode_witness_to_mpt.
Definition to_first:=match to_body with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition to_second:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition to_args1:=match to_body with DecCall _ _ _ a _=>a|_=>[] end.
Definition to_args2:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ a _))=>a|_=>[] end.
Definition to_args3:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ a _))))=>a|_=>[] end.
Definition keep_hash:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq (If _ p _) _)))))=>p|_=>panLang.Skip end.
Definition hash_guard:exp 64:=Cmp asm.NotEqual (Var Local (strlit "nd")) (panLang.Const (n2w 0)).
Definition after_node:=Seq (If hash_guard keep_hash panLang.Skip) (panLang.Return (Var Local (strlit "nd"))).
Definition node_bind:=DecCall (strlit "nd") One node_name to_args3 after_node.
Definition lookup_shape:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ s _ _ _))=>s|_=>One end.
Lemma to_shape:to_body=DecCall (strlit "is_empty") One (strlit "memeq") to_args1 (Seq to_first (DecCall (strlit "r") lookup_shape (strlit "nodedb_lookup") to_args2 (Seq to_second node_bind))).
Proof. vm_compute;reflexivity. Qed.
Definition memeq_of:=match normal_lookup (fst fixed) (strlit "memeq") with Some n=>n|None=>0 end.
Definition memeq_fee:=Eval vm_compute in memeq_of.
Definition nodedb_of:=match normal_lookup (fst fixed) (strlit "nodedb_lookup") with Some n=>n|None=>0 end.
Definition nodedb_fee:=Eval vm_compute in nodedb_of.
Definition keep_of:=match flat_part (op_rows []) op_loops [] keep_hash with Some n=>n|None=>0 end.
Definition keep_fee:=Eval vm_compute in keep_of.
Lemma lows_checked:normal_lookup (fst fixed) (strlit "memeq")=Some memeq_fee /\normal_lookup (fst fixed) (strlit "nodedb_lookup")=Some nodedb_fee.
Proof. vm_cast_no_check(conj (eq_refl (Some memeq_fee)) (eq_refl (Some nodedb_fee))). Qed.
Lemma keep_checked:flat_part (op_rows []) op_loops [] keep_hash=Some keep_fee.
Proof. vm_cast_no_check(eq_refl (Some keep_fee)). Qed.


Definition small_quote p:=flat_part (op_rows []) op_loops [] p.
Lemma small_checked:(match small_quote to_first with Some n=>n<=?100|None=>false end)=true /\(match small_quote to_second with Some n=>n<=?100|None=>false end)=true.
Proof. vm_cast_no_check(conj (eq_refl true) (eq_refl true)). Qed.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+znode.
Print to_fee.


Lemma keep_calls:QaKm.avoids_exception evm_tag grow_calls keep_hash=true.
Proof. vm_compute;reflexivity. Qed.
Definition keep_rest:=match keep_hash with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma keep_shape:keep_hash=DecCall (strlit "h") One (strlit "alloc") [panLang.Const (n2w 32)] keep_rest.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_floor:Qv3.floor_ok keep_rest=true /\Qv3.floor_ok (DecCall (strlit "is_empty") One (strlit "memeq") to_args1 panLang.Skip)=true /\
Qv3.floor_ok (DecCall (strlit "r") lookup_shape (strlit "nodedb_lookup") to_args2 panLang.Skip)=true.
Proof. vm_compute;auto. Qed.
Lemma guard_shape:hash_guard=Cmp asm.NotEqual (Var Local (strlit "nd")) (panLang.Const (n2w 0)).
Proof. reflexivity. Qed.
Definition node_body:=function_body guestFn__decode_witness_node.
Lemma node_checks:Qv3.floor_ok node_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_decl:body_of (FLOOKUP guest_table node_name)=node_body.
Proof. vm_compute;reflexivity. Qed.
Lemma steps_fit:statement_steps to_body<=20 /\statement_steps (DecCall (strlit "r") lookup_shape (strlit "nodedb_lookup") to_args2 (Seq to_second node_bind))<=20 /\statement_steps node_bind<=20 /\statement_steps after_node<=20 /\
statement_steps (If hash_guard keep_hash panLang.Skip)<=20 /\statement_steps (panLang.Skip:prog 64)<=20 /\statement_steps (panLang.Return (Var Local (strlit "nd")):prog 64)<=20 /\statement_steps (Seq to_second node_bind)<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma sizes:keep_fee<=lean_rate /\decode_fee<=lean_rate*31 /\znode+200<=lean_rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque node_body evaluate guest_table source_work fixed op_rows op_loops flat_part walk known upper_map keep_hash to_first to_second to_args1 to_args2 to_args3 lookup_shape.
Section Row.
Context {F:Type} (root:prog 64) (start:state 64 F).
Implicit Types s t u z:state 64 F.
Lemma keep_takes s t r:mapped s ->has_heap s ->evaluate(keep_hash,s)=(r,t) ->alive r=true ->r=None \/(exists v,r=Some (panSem.Return v)) \/r=Some panSem.Break \/r=Some panSem.Continue ->room t+32<=room s /\has_heap t.
Proof.
intros M H E A Kind;pose proof(QbZL.alloc_bind_takes (F:=F) (strlit "h") One (n2w 32) keep_rest (proj1 keep_floor))as T.
rewrite <-keep_shape in T.
assert(S:settles r=true) by(destruct Kind as[->|[(v & ->)|[-> | ->]]];reflexivity).
destruct(T s t r M H E S)as(X & Y);change(w2n (n2w 32:word 64)+0)with 32 in X;exact(conj X Y).
Qed.
Lemma keep_rich s:reached root start keep_hash s ->mapped s ->has_heap s ->forall r t k,evaluate(keep_hash,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps keep_hash s=Some k ->alive r=true ->
k+lean_rate*room t+lean_rate*32<=keep_fee+lean_rate*room s /\has_heap t.
Proof.
intros Site M H r t k E Nt W A.
assert(Q:room t+32<=room s /\has_heap t).
{ refine(keep_takes s t r M H E A _).
destruct r as[[]|];try discriminate A;eauto.
cbn [alive] in A;destruct(name_eqb_spec m evm_tag)as[->|];[|discriminate A].
destruct(@QaKm.avoids_exception_sound evm_tag grow_calls (@grow_calls_free) F keep_hash keep_calls s t _ (proj1 M) E). }
destruct Q as(X & Y);split;[|exact Y].
pose proof(proj1(flat_paid (op_rows []) op_loops root start (op_rows_hold root start [] (List.Forall_nil _)) (op_loops_hold root start) [] keep_hash keep_fee s keep_checked Site M (knows_none F s)) r t k E Nt W)as B.
nia.
Qed.
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Lemma return_alive s e:has_heap s ->alive_at lean_rate s (panLang.Return e) (statement_steps (panLang.Return e:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[v|];[|injection E as <- <-;discriminate A].
destruct(_ <=? _) in E;injection E as <- <-;[|discriminate A];split;[change(room(empty_locals s))with(room s);lia|exact H].
Qed.
Lemma skip_alive s:has_heap s ->alive_at lean_rate s panLang.Skip (statement_steps (panLang.Skip:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <- <-;split;[lia|exact H].
Qed.
Lemma guard_value s w:FLOOKUP (locals s) (strlit "nd")=Some (ValWord w) ->eval s hash_guard=Some (ValWord (if bool_decide(w=n2w 0) then n2w 0 else n2w 1)).
Proof.
intro L;unfold hash_guard;cbn [eval];rewrite L;cbn;unfold asm.word_cmp;destruct(bool_decide(w=n2w 0)) eqn:Z;cbn;
(destruct(bool_decide _) eqn:Z2;first[reflexivity|exfalso;first[apply bool_decide_spec in Z|idtac];first[apply bool_decide_spec in Z2|idtac];first[congruence|
(pose proof(proj2 (bool_decide_spec _) Z) as X;congruence)|(pose proof(proj2 (bool_decide_spec _) Z2) as X;congruence)]]).
Qed.
Lemma after_zero s:has_heap s ->FLOOKUP (locals s) (strlit "nd")=Some (ValWord (n2w 0)) ->alive_at lean_rate s after_node 80.
Proof.
intros H L;pose proof steps_fit as(_ & _ & _ & _ & S1 & S2 & S3 & _).
refine(alive_more lean_rate s _ _ _ (alive_seq lean_rate s _ _ _ _ (alive_if lean_rate s _ _ _ (statement_steps (panLang.Skip:prog 64)) _) (fun u _ Hu=>return_alive u _ Hu)) _);[|lia].
intros w V;rewrite(guard_value s _ L),(proj2 (bool_decide_spec _) eq_refl) in V;injection V as <-;rewrite(proj2 (bool_decide_spec _) eq_refl);exact(skip_alive s H).
Qed.
Lemma seq_split s (p q:prog 64) r t k:evaluate(Seq p q,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (Seq p q) s=Some k ->exists o u j,evaluate(p,s)=(o,u) /\source_work statement_steps p s=Some j /\
(((exists o1,o=Some o1) /\r=o /\t=u /\k=1+j) \/(o=None /\exists i,evaluate(q,u)=(r,t) /\source_work statement_steps q u=Some i /\k=1+(j+i))).
Proof.
intros E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u] eqn:Ei;rewrite <-?source_work_unfold in W;destruct(source_work_total statement_steps p s)as[j Jq];rewrite Jq in W.
exists o,u,j;split;[reflexivity|split;[exact Jq|]];destruct o as[o|].
- left;injection E as <- <-;split;[eexists;reflexivity|split;[reflexivity|split;[reflexivity|injection W as X;exact (eq_sym X)]]].
- right;split;[reflexivity|];destruct(source_work_total statement_steps q u)as[i Iw];rewrite Iw in W;exists i;split;[exact E|split;[exact Iw|injection W as X;exact (eq_sym X)]].
Qed.
Lemma if_split s e c (p q:prog 64) r t k:eval s e=Some (ValWord c) ->c<>n2w 0 ->evaluate(If e p q,s)=(r,t) ->source_work statement_steps (If e p q) s=Some k ->
evaluate(p,s)=(r,t) /\exists h,source_work statement_steps p s=Some h /\k=statement_steps (If e p q)+h.
Proof.
intros V Nc E W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E,W.
rewrite <-?source_work_unfold in W;destruct(bool_decide(c=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|unfold ValWord in E,W;cbn beta iota in E,W;rewrite Z in E,W;cbn [negb] in E,W].
split;[exact E|];destruct(source_work_total statement_steps p s)as[h Hw];rewrite Hw in W;exists h;split;[exact Hw|injection W as X;exact (eq_sym X)].
Qed.
 
Lemma after_rich s w:reached root start after_node s ->mapped s ->has_heap s ->FLOOKUP (locals s) (strlit "nd")=Some (ValWord w) ->w<>n2w 0 ->forall r t k,evaluate(after_node,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps after_node s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+60+lean_rate*room s /\has_heap t.
Proof.
intros Site M H L Nz r t k E Nt W A;pose proof steps_fit as(_ & _ & _ & _ & S1 & S2 & S3 & _).
assert(Z:bool_decide(w=n2w 0)=false) by(destruct(bool_decide(w=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(Vc:exists c,eval s hash_guard=Some (ValWord c) /\c<>n2w 0).
{ eexists;split;[rewrite(guard_value s w L),Z;reflexivity|intro X;apply(f_equal w2n) in X;vm_compute in X;discriminate X]. }
destruct Vc as(c & V & Nc).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Site (seq_left_run _ _ s)) (branch_run _ _ _ s _ V))as Kr;destruct(bool_decide(c=n2w 0)) eqn:Z1 in Kr;[apply bool_decide_spec in Z1;contradiction|cbn [negb] in Kr].
destruct(seq_split s _ _ r t k E Nt W)as(o & u & j & Ei & Jq & Rest).
destruct(if_split s _ c _ _ o u j V Nc Ei Jq)as(Ek & h & Hw & Qj).
destruct Rest as[(_ & -> & -> & Qk)|(-> & i & Eq & Iw & Qk)].
- destruct(keep_rich s Kr M H o u h Ek Nt Hw A)as(X & Y);split;[lia|exact Y].
- destruct(keep_rich s Kr M H None u h Ek ltac:(discriminate) Hw eq_refl)as(X & Y).
destruct(return_alive u _ Y r t i Eq Nt Iw A)as(X1 & Y1);split;[lia|exact Y1].
Qed.
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->alive_at lean_rate s node_bind (znode+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_ & _ & S1 & _);pose proof sizes as(K1 & K2 & K3).
unfold node_bind in E,W,S1,Site;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;discriminate A].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;discriminate A].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s node_name to_args3 body ls rt) by (exists vs;auto).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ Bd M).
pose proof L as L0;rewrite(proj1 M) in L0;unfold lookup_code in L0.
destruct(FLOOKUP guest_table node_name)as[[ps [b sh]]|] eqn:D;[|discriminate L0];destruct(andb _ _) eqn:Cc in L0;[|discriminate L0];injection L0 as Eb El Er.
apply andb_true_iff in Cc as [_ Shs];apply bool_decide_spec in Shs.
assert(Nb:body=node_body) by(rewrite <-Eb;transitivity(body_of (FLOOKUP guest_table node_name));[rewrite D;reflexivity|exact node_decl]).
assert(Dear:alive_at lean_rate (set_locals ls (dec_clock s)) body decode_fee).
{ pose proof(rate_alive _ _ _ _ (decode_holds root start Hot))as Ra;unfold decode_row in Ra;cbn [fst snd] in Ra.
subst b;refine(alive_paid _ _ _ _ (Qawz.hot_rate_lift root start body decode_fee _ _ (set_locals ls (dec_clock s)) _ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some (panSem.Return v) ->zeroish v ->j<=znode).
{ intros v -> Zv;subst b.
refine(proj2 (node_zero ps body sh D vs (set_locals ls (dec_clock s)) _ z j M (eq_sym El) _ Bd Good J) znode v eq_refl eq_refl Zv).
clear -Shs;induction Shs;constructor;assumption. }
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection E as <- <-;discriminate A].
- destruct (andb _ _) eqn:Sh;[|injection E as <- <-;discriminate A].
apply Bool.andb_true_iff in Sh as [Q1 Q2];apply bool_decide_spec in Q1;apply bool_decide_spec in Q2.
destruct(Dear _ _ _ Bd Good J eq_refl)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert(Rz:room z<=room s).
{ refine(proj1 (Qv3.floor_room body (set_locals ls (dec_clock s)) z _ _ M H Bd eq_refl));rewrite Nb;exact(node_checks). }
lazymatch type of W with context [source_work _ after_node ?entry] =>set(en:=entry) in * end.
destruct (source_work_total statement_steps after_node en) as [h Hw];rewrite Hw in W.
destruct (evaluate(after_node,en)) as [o2 y] eqn:Qe;injection E as <- <-.
assert(Rn:reached root start after_node en) by(refine(reached_child _ _ _ _ _ _ Site _);eapply continuation_run;eassumption).
assert(Qk:statement_steps (DecCall (strlit "nd") One node_name to_args3 after_node)+(j+h)=k) by(injection W as X0;exact X0).
destruct v as[[w]| |];try discriminate Q1.
assert(Ln:FLOOKUP (locals en) (strlit "nd")=Some (ValWord w)) by(exact(set_same (set_locals (locals s) z) (strlit "nd") (ValWord w))).
change(room en)with(room z) in *.
lazymatch goal with |-_+_*room ?w<=_ /\_=>change(room w)with(room y) end.
destruct(classic(w=n2w 0))as[->|Nz].
+ pose proof(Cheap _ eq_refl (or_introl eq_refl))as Cj;destruct(after_zero en Y Ln o2 y h Qe Nt Hw A)as(X2 & Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 Cj X2 Rz;nia|exact Y2].
+ destruct(after_rich en w Rn Mz Y Ln Nz o2 y h Qe Nt Hw A)as(X2 & Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 X X2 K1 K2;nia|exact Y2].
- exfalso;injection E as <- <-;cbn [alive] in A;destruct(name_eqb_spec eid evm_tag)as[->|];[|discriminate A].
subst b;exact(Qc6j.called_quiet _ _ _ _ _ z exn Qc6j.node_listed D (M:mapped (set_locals ls (dec_clock s))) Bd).
Qed.
Lemma small_alive s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->alive_at lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|] eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(flat_paid (op_rows []) op_loops root start (op_rows_hold root start [] (List.Forall_nil _)) (op_loops_hold root start) [] p n s Sq Re M (knows_none F s))as(B & Fl).
exact(alive_more lean_rate s p _ _ (alive_flat lean_rate s p n Fl M H B) Q).
Qed.
Lemma low_call s f args body ls rt n:normal_lookup (fst fixed) f=Some n ->mapped s ->QJ.entry_call s f args body ls rt ->Qf4.work_at (set_locals ls (dec_clock s)) body n.
Proof.
intros Q M (vs & _ & L & _) r t k E Nt W;rewrite(proj1 M) in L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f)as[[ps [b sh]]|] eqn:D;[|discriminate L];destruct(andb _ _);[|discriminate L];injection L as <- <- <-.
exact(proj1(fixed_good F) f _ _ _ _ D Q (set_locals _ (dec_clock s)) r t k M E Nt W).
Qed.
Theorem decode_alive:alive_row lean_rate root start (to_name,([top;top],to_fee)).
Proof.
intros ps body sh D s vs Site M H _ _ _;cbn [fst snd] in *.
assert(Eb:body=to_body) by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity);subst body.
pose proof steps_fit as(S0 & S1 & _ & _ & _ & _ & _ & S2);rewrite to_shape in Site,S0 |-*.
refine(alive_more lean_rate s _ _ _ (alive_bind_flat lean_rate 0 s _ _ _ _ _ memeq_fee (1+(100+(20+(nodedb_fee+(1+(100+(znode+100)))-lean_rate*0)))) M H (fun body ls rt En=>low_call s _ _ body ls rt _ (proj1 lows_checked) M En) (proj1 (proj2 keep_floor)) _ _) _).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(alive_seq lean_rate en _ _ _ _ (small_alive en to_first (proj1 small_checked) (reached_child _ _ _ _ _ _ Ren (seq_left_run _ _ en)) Me He) _).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren (seq_right_run _ _ en u Eu))as Ru;pose proof(mapped_preserved _ _ _ _ Eu Me)as Mu.
refine(alive_more lean_rate u _ _ _ (alive_bind_flat lean_rate 0 u _ _ _ _ _ nodedb_fee (1+(100+(znode+100))) Mu Hu (fun body ls rt En=>low_call u _ _ body ls rt _ (proj2 lows_checked) Mu En) (proj2 (proj2 keep_floor)) _ _) _).
+ intros;lia.
+ intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(alive_seq lean_rate e2 _ _ _ _ (small_alive e2 to_second (proj2 small_checked) (reached_child _ _ _ _ _ _ R2 (seq_left_run _ _ e2)) M2 H2) _).
intros u2 E2 Hu2;exact(node_alive u2 (reached_child _ _ _ _ _ _ R2 (seq_right_run _ _ e2 u2 E2)) (mapped_preserved _ _ _ _ E2 M2) Hu2).
+ clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+znode<=to_fee) by(vm_compute;discriminate);lia.
Qed.
End Row.
End QcIJ.

Module Qc6k.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QaGy.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.



Import Qa5h Qbn6 QbqU QbZX.
Import Qc6i QbeS.

Import Qayo QaVb Qbue QbeS.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition later_names:=List.filter (fun a=>negb (name_eqb (fst a) (strlit "decode_witness_to_mpt"))) late_names.
Definition to_row:rate_row:=(QcIJ.to_name,([top;top],QcIJ.to_fee)).
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names (to_row::ws_row::fold_alive lean_rate T X P 200 tab_names ((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 rate_plan (low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 create_plan (low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 exit_plan (low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200 [(strlit "op",a)] dispatcher.
Definition low_mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of (low_arm T X P (low_mid T X P)) paid_ranges.
Definition low_mid_flat_of:=match low_mid_most with Some n=>n|None=>0 end.
Definition low_mid_flat:=Eval vm_compute in low_mid_flat_of.
Print low_mid_flat.
Lemma low_mid_checked:is_some low_mid_most low_mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of (low_arm T X P (low_high T X P)) split_all.
Definition low_high_flat_of:=match low_high_most with Some n=>n|None=>0 end.
Definition low_high_flat:=Eval vm_compute in low_high_flat_of.
Print low_high_flat.
Lemma low_high_checked:is_some low_high_most low_high_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_select R:=lwalk lean_rate (op_rows extras) op_loops [] R 200 [] frame_step_select.
Definition low_select_flat_of:=match low_select [(dispatch_name,([top],low_high_flat))] with Some n=>n|None=>0 end.
Definition low_select_flat:=Eval vm_compute in low_select_flat_of.
Print low_select_flat.
Lemma low_select_checked:is_some (low_select [(dispatch_name,([top],low_high_flat))]) low_select_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid (op_rows extras) X in lwalk lean_rate T X P (low_exit T X P) 200 [] frame_finish_select.
Definition low_exit_flat_of:=match low_exit_quote with Some n=>n|None=>0 end.
Definition low_exit_flat:=Eval vm_compute in low_exit_flat_of.
Print low_exit_flat.



Local Opaque evaluate guest_table guestAst source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk fold_live op_rows op_loops fold_rates fold_alive grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre pre_new).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Lemma low_base_hold P:List.Forall (given_on root start) P ->List.Forall (alive_row lean_rate root start) (low_base (op_rows P) op_loops (op_paid (op_rows extras) op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof (paid_hold root start Given Pre Hot) as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(QcIJ.decode_alive root start Hot)|constructor;[exact(rate_alive _ _ _ _ (ws_holds root start Given))|]]].
apply fold_alive_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _ (rate_alive _ _ _) Q).
Qed.
Lemma low_mid_hold:List.Forall (alive_row lean_rate root start) (low_mid (op_rows extras) op_loops (op_paid (op_rows extras) op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact (paid_hold root start Given Pre Hot)|exact(low_base_hold extras Given)]. Qed.
Lemma low_high_hold:List.Forall (alive_row lean_rate root start) (low_high (op_rows extras) op_loops (op_paid (op_rows extras) op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact (paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
Lemma low_dispatch_alive:alive_row lean_rate root start (dispatch_name,([top],low_high_flat)).
Proof.
intros ps body sh D s vs Site M H _ _ _.
cbn [fst] in D;rewrite dispatch_decl in D;injection D as _ <- _.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid _ _ _ a (is_some_eq _ _ low_high_checked) Ia)as(j & Q & Le).
exact(alive_more _ _ _ _ _ (lwalk_ok _ _ _ _ _ root start (op_rows_hold root start extras Given) (op_loops_hold root start) (paid_hold root start Given Pre Hot) low_high_hold 200%nat _ _ _ s Q Site M H Kn) Le).
Qed.
Lemma low_select_alive s:reached root start frame_step_select s ->mapped s ->has_heap s ->alive_at lean_rate s frame_step_select low_select_flat.
Proof.
intros Site M H;assert(D:List.Forall (alive_row lean_rate root start) [(dispatch_name,([top],low_high_flat))]) by(constructor;[exact low_dispatch_alive|constructor]).
refine(lwalk_ok _ _ _ [] _ root start (op_rows_hold root start extras Given) (op_loops_hold root start) (List.Forall_nil _) D 200%nat _ _ _ s (is_some_eq _ _ low_select_checked) Site M H (knows_none F s)).
Qed.


End Alive.
End Qc6k.

Module QdK6.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QaGy.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import Qbue Qc6k.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk op_rows op_loops fold_rates fold_alive fold_live grow.
 
Definition low_quick_price:=Eval vm_compute in 139+low_mid_flat.
Definition low_cleanup_price:=Eval vm_compute in 31+low_exit_flat.
Definition low_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+low_exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre pre_new).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Let skip:=[84;85;240;245].
Lemma low_ranges:List.forallb (fun v=>orb (listed skip v) (List.existsb (fun a=>insideb a v) paid_ranges)) all_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive (s:state 64 F) a:List.In a paid_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s [(strlit "op",a)] ->alive_at lean_rate s dispatcher low_mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(most_paid _ _ _ a (is_some_eq _ _ low_mid_checked) Ia)as(j & Q & Le).
exact(alive_more _ _ _ _ _ (lwalk_ok _ _ _ _ _ root start (op_rows_hold root start extras Given) (op_loops_hold root start) (paid_hold root start Given Pre Hot) (low_mid_hold root start Given Pre Hot) 200%nat _ _ _ s Q Site M H Kn) Le).
Qed.
Theorem low_opcodes s t k:reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
has_heap t /\room t<=room s /\
(k+lean_rate*room t<=low_quick_price+lean_rate*room s \/(exists b j,List.In (w2n b) skip /\~cleanup_step s t k /\open_round s t b j /\k<=139+j) \/cleanup_step s t k).
Proof.
intros At M Heap Run W.
destruct(floor_room _ s t None floor_round M Heap Run eq_refl) as [Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof low_ranges as All.
destruct(classic(cleanup_step s t k)) as [Clean|NC];[right;right;exact Clean|].
destruct(frame_iteration_split s t k (proj1 M) Run W) as [Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=frame_call_state (before_selection s) pc) in *;set(entry:=dispatch_entry at_call (w2w b)) in *.
destruct(frame_call_execution at_call u _ j' (proj1 M) Byte Go J') as (z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as [(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room (state_frame t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ E (M:mapped entry)).
pose proof(guest_quote_sound statement_steps 3 _ _ frame_handler_quote (set_var (strlit "err") exn (set_locals (locals at_call) z)) h (proj1 Mz) H) as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room (state_frame t)<=room z);rewrite Same;exact(proj1(floor_room _ (set_var (strlit "err") exn (set_locals (locals at_call) z)) u None floor_error Mz Hz Handler eq_refl)). }
destruct Cost as (Cost & r & E & Nt & Rs & Low).
destruct(listed skip (w2n b)) eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as (v & In & Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _) All (w2n b) (byte_listed b)) as Rg;cbv beta in Rg;rewrite Open in Rg;cbn [orb] in Rg.
apply List.existsb_exists in Rg as (a & Ia & Ha).
pose proof(reached_iteration_dispatch root start s t k pc (proj1 M) At Run W NC Pc) as Call.
pose proof(reached_dispatch_entry root start at_call u _ (proj1 M) Call Byte Go) as There.
assert(Kn:knows entry [(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn [rassoc] in Ry;destruct(name_eqb_spec y (strlit "op")) as [->|];[|discriminate Ry];injection Ry as <-.
unfold entry,dispatch_entry in Ly;cbn [set_locals locals] in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(insideb_sound a _ Ha). }
destruct(mid_alive entry a Ia There (M:mapped entry) (Heap:has_heap entry) Kn r z j E Nt J Rs) as [Paid Hz].
specialize(Low Hz);change(room entry) with(room s) in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change low_quick_price with(139+low_mid_flat);lia.
Qed.
End Round.
End QdK6.

Module Qbly.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbQ Qawc QxR QawB QaxK QawC QawD.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaL QaB QaQs.
Import extra.
Import QaQt QaM Qhi QOx.
Import QaBY QaQr Qau0 QayB Qax9 QaA1 Q45 Qapj Qiv QaAD.
Import Qaw1 Qgt Qcc Qgu QaCy QaCz Qe5 QaC7 QgR Qaem Qa6 QaC8.
Import lemmas.
Import QaA1 Qa9P Qa6 QxR QayR QanY Qapj QaC.
Import QazI QbE9 QuZ Qboh QJj QbgT QblF Qau QZ Qdj.
Import alignment.
Import Quu QlC Qa8.
Import QIW QaGE QdG Q07 Qd0 QdQ Qyi Qa0a Qa2F QaqJ.

Import QaL QJ QbBi Qa3R QbT5 Qaj QN QaGD.

Import Q8r Q6Z Qmq QU QT QQ QbO Qaa.
Import Qag Qcc.
Import Classical.
Import Qab.
Import Base Classical.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Import Qax Qf4 QdG.
Import Q1u.
Import QJ.
Import Qmq Qa3R QbT5 QaQt Qbu QRH Qb7x QaGE QaGD QaL QgF QyH.
Import QIW Qa5l QOy Q2s QbgT QaqJ.
Import QbT4 QbO Qa2F QU QbOo.
Import QjY.
Import Qc0 Qaq Qhz Qvw QY Qaj MessageFields.
Import QcJw.
Import panSem.
Import QN QT QU Qaj QY Qag QQ Qau QaL Qdj QhS QaT QJ Qpo.
Import QjY Qc0 Qab.
Import QbBi Qa3R Qmq QaOF QaV8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Definition few_pair_limit:=881.


Theorem few_pair_count {F} (s t:state 64 F) ev balance q r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(pair_meter,s)=(None,t) ->
exists left,memory t (ev+n2w 64)%w=panSem.Word left /\w2n left+pair_fee(w2n q)=w2n balance /\w2n q<=few_pair_limit.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Run & _ & ->).
change(match eval s pairing_charge_expr with Some v=>Some[v]|None=>None end=Some vs) in Args.
rewrite(pair_fee_eval s q r QR) in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(charge_gas_debit entry mid ev balance (n2w(pair_fee(w2n q))) ret Ev eq_refl Gas Run) as (left & Cell & Eq) end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold few_pair_limit;lia]].
Qed.
Lemma few_check_entry {F} (charge paid at_call:state 64 F) ev balance q rem pc ls rt:
code charge=guest_table ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge (gas_load(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(pair_meter,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call (strlit "bn254_pairing_check") check_args pc ls rt ->
pc=function_body guestFn_bn254_pairing_check /\has_word (set_locals ls(dec_clock at_call)) (strlit "n_pairs") q /\w2n q<=few_pair_limit.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(length_fallthrough _ _ Guard);subst at_call.
destruct(few_pair_count _ _ _ _ _ _ C Ev G QR Fit Cap E) as (left & _ & _ & Bound).
assert(Loc:locals paid=locals charge) by (exact(proj1(QaZ.discard_done _ _ _ _ E))).
destruct Entry as (vs & Args & Look & _).
change(check_args) with ([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64)) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval paid (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]))) as [ptr|] eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid (RField 0(Var Local(strlit "qr")))=Some(ValWord q)) by (cbn [eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(function_body guestFn_bn254_pairing_check,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition few_inputs {F} (s:state 64 F):=exists ev balance q rem,
code s=guest_table /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s (gas_load(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
pair_fee(w2n q)<dimword 64 /\w2n balance<=30002500.

Definition few_debits {F} (s:state 64 F):=forall caller,
caller_path checker_binding bind_result caller pre_pair s ->exists charge paid,
few_inputs charge /\evaluate(pair_meter,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition few_meter_balance {F} (s:state 64 F):=exists ev bal,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s (gas_load(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma few_balance_preserved {F} (s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->
few_meter_balance s ->few_meter_balance t.
Proof.
intros Frame Domain (ev & bal & Ev & Read & Cap);unfold memory_globals in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold gas_load in Read|-*;cbn [eval] in Read|-*.
rewrite (gas_address_eval s _ _ _ Ev) in Read;rewrite (gas_address_eval t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem few_balance_debit {F} (s caller:state 64 F) n:
mapped s ->pairing_input_length s n ->w2n n<=2^32 ->few_meter_balance s ->
caller_path checker_binding bind_result caller pre_pair s ->
exists charge paid,few_inputs charge /\evaluate(pair_meter,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(wrapper_division_frame _ _ _ (proj1 M) Len Path) as (charge & paid & Frame & Code & QR & R & Fee & Guard).
pose proof(path_mapped _ _ _ _ M R) as MC.
destruct(few_balance_preserved s charge Frame (eq_trans(proj2 MC)(eq_sym(proj2 M))) Balance)
as (ev & bal & Ev & G & Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply pairing_fee_fits_length;exact Fit|].
pose proof(N.div_mod (w2n n) 192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition few_message_inputs {F} (s:state 64 F):= exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s (ev+n2w 112)%w /\gas_cell s ev 112=panSem.Word msg /\
memaddrs s (msg+n2w 96)%w /\gas_cell s msg 96=panSem.Word n /\
memaddrs s (ev+n2w 64)%w /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=30002500.
Lemma few_input_debit {F} (s:state 64 F):mapped s ->few_message_inputs s ->few_debits s.
Proof.
intros M (ev & msg & n & gas & Ev & DM & Msg & DN & Len & DG & Gas & Fit & Cap) caller.
apply(few_balance_debit s caller n M).
- exists msg;split;[exact(frame_slot_read _ _ _ _ Ev DM Msg)|].
set (st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st (panLang.Load One (QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(frame_slot_read _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 112=panSem.Word msg /\
gas_cell s msg 96=panSem.Word n /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=30002500.

Lemma frame_values_preserved {F} (s t:state 64 F):
memory_globals t=memory_globals s ->frame_values s ->frame_values t.
Proof.
intros Fm (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap);unfold memory_globals in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold gas_cell in *;rewrite Mem,Gl;auto 8.
Qed.
Theorem few_funds_wrapper {F} (s:state 64 F):mapped s ->frame_values s ->few_debits s.
Proof.
intros Map (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap) caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl P) as (v & Read).
assert(DM:memaddrs s (ev+n2w 112)%w) by exact(loaded_address s (gas_addr(strlit "ev")112) _ v (gas_address_eval s _ ev _ Ev) Read).
pose proof(frame_slot_read s ev 112 msg Ev DM Msg) as M.
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl M P) as NPath.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl NPath) as (v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s (msg+n2w 96)%w) by exact(loaded_address st (QU.increment(strlit "msg")(n2w 96)) _ v' (increment_eval st (strlit "msg") msg (n2w 96) eq_refl) ReadN).
assert(L:pairing_input_length s n).
{ exists msg;split;[exact M|];change(eval st (panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction]. }
destruct(wrapper_division_frame _ _ _ (proj1 Map) L Path) as (charge & paid & Frame & C & QR & R & Fee & Guard).
unfold memory_globals in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
pose proof(paid_meter_address charge paid ev _ _ C EvC QR Fee) as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(few_input_debit s Map _ caller Path);exists ev,msg,n,gas;repeat first [assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End Qbly.

Module Qc6l.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qax9 QawD Qau0 QbJC QawC Qawc Q45 QaAD Qapj QaGD QgF QyH QdG QaF QcG QL6 Qf4 QU.
Import QbFi QcJO Qb7t QQf QcgO QayB.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbQ Qawc QxR QawB QaxK QawC QawD.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaL QaB QaQs.
Import extra.
Import QaQt QaM Qhi QOx.
Import QaBY QaQr Qau0 QayB Qax9 QaA1 Q45 Qapj Qiv QaAD.
Import Qaw1 Qgt Qcc Qgu QaCy QaCz Qe5 QaC7 QgR Qaem Qa6 QaC8.
Import lemmas.
Import Qbbv Qbc2.
Import QaXu.
Import alignment.
Import QblE Qbq2 QaXu.
Import QbxA.
Import QbBh Qbxz Qbu QaGE QdG QgT.
Import QbUf QbJS QbOs QbgT Qboh QblF Qa9P QuZ Qax QRH.
Import Parameters SourceSemantics.

Import QkS Qcg5 QbE9 QxR QaI.
Import Qb7R QtZ Qctj Qchl Qae QZ.
Import Qb7S Qcg4.
Import Base Classical.
Import words alignment.
Import list.
Import asm.

Import SourceSemantics.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import QsF QL2.


Import QbNM QL2 QaHE QaM QgF QdG QrL.
Import QM1.

Import QgF Qa5l QaV0 Q5H.
Import Qbu QaQt QaLK QaQs QaGE QbgT QRH.
Import Qcg4 Qc3A QcHb Qax9.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Definition rotate_plan:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition rotate_state:state2:=List.fold_left (take trial_text) rotate_plan inverse_state.
Definition rotate_price:N:=586759.
Example rotate_checked:option_map rc (plan_price trial_text rotate_state 420 rotate_after_division [])=Some rotate_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rotate_state_good F:good F rotate_state.
Proof. unfold rotate_state;apply(plan_good F trial_text (trial_text_ok F));exact(inverse_state_good F). Qed.
Lemma state_sound {F} (st:state2) n p c:good F st ->option_map rc (plan_price trial_text st n p [])=Some c ->@fine_budget F statement_steps p c.
Proof.
intros [Env All] B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p []) as [o|] eqn:B;[|discriminate B0];injection B0 as <-.
exact(proj1 (price_sound _ _ n F (known_ok F _ _ Env All) (any_loop_ok F trial_text (trial_text_ok F) _ Env) p s [] o M (knows_none F s) B r t k E Nt W)).
Qed.
Lemma rotation_work {F}:@fine_budget F statement_steps rotate_after_division rotate_price.
Proof. exact(state_sound rotate_state 420 rotate_after_division rotate_price (rotate_state_good F) rotate_checked). Qed.
Local Opaque rotate_price.
Definition rotation_run:N:=1+(913789+rotate_price).
Definition rotation_tight:N:=1000+rotation_run.
Theorem tight_reduce_rotate_work {F} (s:state 64 F) a b qb n lead inv v:
n<13 ->fq_inv_result lead inv ->array_disjoint a b ->array_disjoint qb a ->array_disjoint qb b ->
full_context s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->degree_certificate s a 13 v ->
Qf4.work_at s reduce_then_rotate rotation_run.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(division_start_index s a v Slot Cert) as [fuel Index].
apply(sequence_work_at (panLang.While division_guard division_iteration) rotate_after_division 913789 rotate_price s (proj1 Ctx)).
- exact(full_division_price_sound s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@rotation_work F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition tight_outer:=statement_steps euclid_outer+(statement_steps euclid_outer+(before+rotation_tight))*14.
Hypothesis Before:@fine_budget F statement_steps (before_mark reduction_site_mark euclid_pass) before.
Hypothesis Finish:@fine_budget F statement_steps inverse_finish finish.
Hypothesis Start:@fine_budget F statement_steps (before_mark inverse_driver_mark QaGE.inverse_body) start.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.
Lemma tight_pass_work (s t:state 64 F) r k:mapped s ->full_pass_arrays s ->
evaluate(euclid_pass,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_pass s=Some k ->k<=before+rotation_tight.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(cut_or_visit _ _ _ _ inverse_normal_tail s) as [[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M (eq_trans BE E) Good (eq_trans BW W));unfold rotation_tight,rotation_run in *;lia.
- destruct(path_result _ _ _ _ _ Path _ _ E) as (last & Run).
destruct(source_work_total statement_steps reduce_then_rotate u) as (j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J) as (z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate) PW) as Paid.
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(tight_reduce_rotate_work u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J) as Suffix.
unfold rotation_tight,rotation_run in *;lia.
Qed.
Lemma tight_outer_work (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(euclid_outer,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_outer s=Some k ->k<=tight_outer.
Proof.
intros M Work E Good W.
set(inv:=fun (st:state 64 F)(n:N)=>mapped st /\installed_full_workspace st /\n=1+divisor_rank st).
assert(B:k<=statement_steps euclid_outer+(statement_steps euclid_outer+(before+rotation_tight))*(1+divisor_rank s)).
{ eapply(ranked_fine_work statement_steps euclid_guard euclid_pass inv (before+rotation_tight));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u [Map [(a & b & qb & x & y & tmp & Init) ->]] G NZ C Run NT.
pose proof(tick_full_workspace _ _ _ _ _ _ _ Init) as At.
assert(A:full_pass_arrays(dec_clock st)) by (apply full_workspace_arrays;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(tight_pass_work (dec_clock st) _ _ _ Map A Run NT H)|].
destruct exit as [[]|];try lia;try solve[exfalso;exact(pass_cont_free _ _ _ Run)].
exists(1+divisor_rank u);split.
- pose proof(full_array_pass_decreases (dec_clock st) _ _ Map A Run (or_introl eq_refl)) as Drop.
assert(Same:divisor_rank(dec_clock st)=divisor_rank st).
{ unfold divisor_rank;change(locals(dec_clock st)) with (locals st);destruct(FLOOKUP(locals st)(strlit "r1")) as [[[b0]|fs|nm fs]|];try reflexivity;apply rank_same_memory;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(full_workspace_after_pass (dec_clock st) u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold tight_outer;pose proof(divisor_rank_cap s);nia.
Qed.
Local Opaque euclid_outer inverse_finish.
Lemma tight_driver_work (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(inverse_driver,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps inverse_driver s=Some k ->
k<=1+tight_outer+finish.
Proof.
intros M I E NT W;rewrite driver_shape in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(evaluate(euclid_outer,s)) as [[exit|] mid] eqn:Loop.
- injection E as R T;subst r t;destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(tight_outer_work _ _ _ _ M I Loop NT J);rewrite <-!source_work_unfold,J in W;injection W as <-;change(1+j<=1+tight_outer+finish);lia.
- destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(tight_outer_work _ _ _ _ M I Loop ltac:(discriminate) J) as Outer.
destruct(source_work_total statement_steps inverse_finish mid) as (h & H).
pose proof(Finish mid r t h
(mapped_preserved _ _ _ _ Loop M) E NT H).
rewrite <-!source_work_unfold,J,H in W;injection W as <-;change(1+(j+h)<=1+tight_outer+finish);lia.
Qed.
Theorem tight_initialized_work (s t:state 64 F) r k:
mapped s ->full_inverse_initialized s ->evaluate(QaGE.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps QaGE.inverse_body s=Some k ->k+1<=start+(1+tight_outer+finish).
Proof.
intros M Init E NT W;exact(observed_cut_price _ _ _ _ start (1+tight_outer+finish) s r t k driver_path Start ltac:(lia)
(fun u P Mu r' t' j=>tight_driver_work u t' r' j Mu (Init u P)) M E NT W).
Qed.
Theorem tight_inverse_work (s t:state 64 F) r k:
mapped s -> evaluate(QaGE.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps QaGE.inverse_body s=Some k ->k+1<=start+(1+tight_outer+finish).
Proof.
intros M E NT W;apply(tight_initialized_work s t r k M);try assumption.
intros u Path;destruct(raw_inverse_workspace s u M Path) as (hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:has_word st(strlit "r0") hp) by(unfold has_word;rewrite Loc;cbn [raw_bind array_names List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(initialized_base_access st u hp Map Ptr Init) as Dom.
assert(Space:inverse_space hp).
{ split;[exact(proj1(ordinary_cell _ Dom))|split;[rewrite(raw_layout_value hp 6 Dom ltac:(lia)) in Bound;exact Bound|exact(ordinary_aligned_cell hp Dom)]]. }
refine(allocated_full_workspace u hp _ Space (layout_after_initialization st u hp (raw_workspace_layout st hp ls Dom Loc) Init)).
exact(Qab.path_mapped _ _ _ _ Map (path_visits _ _ _ _ _ Init _ _ (reached_root initialized_body st))).
Qed.
End Sharp.
Definition tight_inverse:N:=Eval vm_compute in start_price+(1+tight_outer before_price+finish_price).
Print tight_inverse.
Section Sound.
Context {F:Type}.
Local Opaque modexp_table normal_lookup inverse_state.
Theorem tight_work:@fine_budget F statement_steps (function_body guestFn_fq12_inv) tight_inverse.
Proof.
pose proof(f_equal (fun a=>fst (fst a)) straight_checked) as A;pose proof(f_equal (fun a=>snd (fst a)) straight_checked) as C;pose proof(f_equal snd straight_checked) as D;cbn [fst snd] in A,C,D.
intros s r t k M E Nt W.
pose proof(tight_inverse_work before_price finish_price start_price (open_sound _ _ _ A) (open_sound _ _ _ C) (open_sound _ _ _ D) s t r k M E Nt W) as L.
change(start_price+(1+tight_outer before_price+finish_price)) with tight_inverse in L;lia.
Qed.
End Sound.
End Qc6l.

Module QdK7.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG QaF QN QT QU QQ QdG QgF QrL Qa5l QaXg QhH QrR.
Import QuS QM1 QaFh QawZ QcHb.
Import Qc6l.
Open Scope N_scope.

 
Definition few_table:=curve_table |+ (strlit "fq12_inv",tight_inverse).
Lemma few_table_sound {F}:@normal_env F (normal_lookup few_table).
Proof.
assert(D:FLOOKUP guest_table (strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))) by (vm_compute;reflexivity).
exact(put_body_bound _ _ _ _ _ _ curve_table_sound D tight_work).
Qed.
Definition few_rows:list row:=Eval vm_compute in List.fold_left (more_rows few_table) bn_steps ([]:list row).
Lemma few_computed:list_eqb row_eqb (List.fold_left (more_rows few_table) bn_steps []) few_rows=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma few_checked:List.fold_left (more_rows few_table) bn_steps []=few_rows.
Proof. exact(list_same _ row_same _ _ few_computed). Qed.
Theorem few_rows_sound {F}:List.Forall (row_fine F) few_rows.
Proof. exact(eq_ind _ (fun T=>List.Forall (row_fine F) T) (derived_rows few_table bn_steps few_table_sound [] (List.Forall_nil _)) _ few_checked). Qed.
End QdK7.

Module Qc6m.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.
Import Qax Qf4 QdG.
Import Q1u.
Import QJ.
Import Qmq Qa3R QbT5 QaQt Qbu QRH Qb7x QaGE QaGD QaL QgF QyH.
Import QbBi QaOF QaV8.
Import QU QaFh QuS QM1 QawZ QcHc.
Local Opaque evaluate guest_table source_work.
Import Qbly Qc6l QdK7.
 
Definition few_pairs:renv:=[(strlit "n_pairs",(0,few_pair_limit))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price few_table few_rows 6000 pairing_check few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
 
Lemma body_from_known {F} m T n p l k0 (s:state 64 F):@normal_env F (normal_lookup m) ->List.Forall (row_fine F) T ->
match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->work_at s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l) as [o|] eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite <-C;unfold body_price in B.
exact(proj1 (price_sound _ _ n F (known_ok F m T Env All) (loop_ok F m Env) p s l o M K B r t k E Nt W)).
Qed.
Local Opaque few_table few_rows body_price price.
Theorem few_check_work {F} (s:state 64 F) q:mapped s ->has_word s (strlit "n_pairs") q ->w2n q<=few_pair_limit ->work_at s pairing_check few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn [rassoc] in A;destruct(name_eqb_spec x (strlit "n_pairs")) as [->|];[|discriminate A];injection A as <-.
unfold has_word in Q;rewrite Q in V;injection V as <-;apply inside_of;cbn [fst snd];lia. }
exact(body_from_known few_table few_rows 6000 pairing_check few_pairs few_check_price s few_table_sound few_rows_sound few_computed M K).
Qed.
Definition few_wrapper_price:N:=payment_prefix_cost+statement_steps bind_result+few_check_price+post_check_cost.
Theorem few_wrapper_work {F} root (start s:state 64 F):
reached root start pre_pair s -> mapped s ->
few_debits s ->
work_at s pre_pair few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set (suffix:=statement_steps bind_result+(few_check_price+post_check_cost)).
assert(Suffix:forall u,caller_path checker_binding bind_result u pre_pair s ->mapped u ->work_at u bind_result suffix).
{ intros u Path Mu.
pose proof(path_visits _ _ _ _ _ Path _ _ R) as Bind.
destruct(Inputs u Path) as (charge & paid & Values & Meter & Guard).
destruct Values as (ev & bal & q & rem & C & Ev & G & QR & Fit & Cap).
change(work_at u (DecCall (strlit "res") One (strlit "bn254_pairing_check") check_args post_check)
(statement_steps bind_result+(few_check_price+post_check_cost))).
apply(entry_binding_work _ _ _ _ _ few_check_price post_check_cost _ Mu).
- intros body ls rt Entry.
destruct(few_check_entry _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry) as (-> & Count & Bound).
exact(few_check_work _ q (Mu:mapped (set_locals ls (dec_clock u))) Count Bound).
- exact(@normal_quote_sound F _ scalar_table_sound _ _ post_price). }
pose proof(observed_cut_price _ _ _ _ payment_prefix_cost suffix s r t k checker_cut
(@normal_quote_sound F _ scalar_table_sound _ _ prefix_price)
ltac:(unfold suffix,post_check_cost;lia) Suffix M E NT W).
unfold few_wrapper_price,suffix in *;lia.
Qed.
Theorem few_pairs_work {F} root (start s:state 64 F):reached root start pre_pair s ->mapped s ->frame_values s ->work_at s pre_pair few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M (few_funds_wrapper s M V)). Qed.
End Qc6m.

Module QbEX.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import Qaub QbZb Q5H QaV0 Qa3R QaV8.
Import Qc5k QcH5.
Import Qavq Qbly Qc6m.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition few_row:rate_row:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops (few_row::grown_rows) 200 [] run_body.
Lemma few_computed:is_some (walk lean_rate base_rows no_loops (few_row::grown_rows) 200 [] run_body) few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) round_given.
Definition pairs_funded:Prop:=forall s,reached root start pre_pair s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->returns_paid lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _ (List.Forall_cons _ _ (grown_hold root start Given)) (is_some_eq _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(at_flat lean_rate s _ _ pair_floor M H (few_pairs_work root start s Re M (V s Re M))).
Qed.
End Prices.
End QbEX.

Module Qbuf.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
 
 
Definition pair_mark (p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark pre_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(excluded_entry pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s pre_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=guest_table ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->calls_here c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(first_named_call pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F) name:evaluate(nullary_leaf name,s)=(None,t) ->False.
Proof.
unfold nullary_leaf;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s)) as [[o|] u];[discriminate|].
rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name (s u:state 64 F):evaluate(If(pre_guard i)(nullary_leaf name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s (pre_guard i)) as [[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn [evaluate_body];congruence].
Qed.
Fixpoint last_free p (plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name (s x:state 64 F) c a:lreach(nullary_leaf name)s c x ->calls_here c check_name a ->x=s.
Proof.
intros L Here;unfold nullary_leaf in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(first_lchild _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p (plan:pre_plan p):last_free p plan=true ->forall (s x:state 64 F) c a,lreach p s c x ->calls_here c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn [last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(no_call_reach _ _ _ _ _ _ L Here Free).
- unfold pre_arm in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(first_lchild _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(no_call_reach _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ pre_route=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match pre_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=guest_table ->reached pre_pair s pre_pair e ->e=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(child_code _ _ _ _ C Edge)as Cu.
destruct pre_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(excluded_reach pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=guest_table ->frame_values s ->pairs_ok pre_body s.
Proof.
intros C V;refine(pairs_lexical [check_name] pre_body s C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ pre_route route_free _ _ _ _ L Here)as ->.
assert(b=pre_pair)as -> by(rewrite(Qdb.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _ (C:code(set_locals ls(dec_clock s))=guest_table) In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End Qbuf.

Module QbZY.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbuf Qrw Qpm Qa4 QasV Qbt Qbp Qag.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->calls_here site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->finish_or_error o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example entry_checked:forallb(excluded_entry run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->calls_here site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true) by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct entry_checked as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->gas_cell en msg 96=panSem.Word n ->
gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(lreach_reached _ _ _ _ L)as At;pose proof(path_code _ _ C _ _ At)as Cx.
assert(b=pre_body)as -> by(rewrite(Qdb.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold gas_cell in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=guest_table ->
(forall p,reached start_body entry prologue p ->state_frame p=state_frame entry ->pairs_ok prologue p) ->pairs_ok start_body entry.
Proof.
intros C All.
refine(pairs_lexical [strlit "frame_prologue"] start_body entry C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qdb.entry_body x _ _ _ _ _(path_code _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QbZY.

Module Qcr5.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbuf Qrw Qpm Qa4 QasV Qbt Qbp Qag.
Local Opaque evaluate guest_table guestAst.
Import QbZY QJn Qaru Qazi QqF QUE QSz Qjm.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
 
Theorem transfer_cells input ctxt s0 k lower (entry en:S) cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start start_body entry ->late_run lower start_body entry ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->readable_start_mode entry child cr msg ->
reached start_body entry prologue en ->state_frame en=state_frame entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(start_body,entry)))).
{ destruct(evaluate(start_body,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(readable_paid_prologue_word input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:active_child en child)by(change(active_child(state_frame en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:fresh_logs_above en child(cr+n2w 103)%w).
{ apply(fresh_log_fields_memory_frame entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->calls_here site(strlit "emit_transfer_log")args ->fresh_logs_above x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(fresh_log_fields_memory_frame en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(returning_prologue_prefix_cell input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(creation_emitter_record input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia) High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more (z p:S)m child:=exists entry cr,reached open_target z start_body entry /\reached start_body entry prologue p /\state_frame p=state_frame entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child(cr+n2w 103)%w /\
gas_cell p child 64=gas_cell z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached open_target z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical [strlit "frame_start"] open_target z (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Em) Fr
ltac:(rewrite Ge;exact Ev) ltac:(rewrite Ge;exact Cur) ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=start_body)by(rewrite(Qdb.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(state_frame p=state_frame x)in Ep.
 
assert(Gas:gas_cell x child 64=gas_cell z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:continuation_word op)by(exists rec;rewrite Ge;exact Cur).
pose proof(returned_frame_open_length op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(load_cell_word op m 120)Open)as Length.
destruct(frame_open_message_memory op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(load_cell_word op m 120)Length(load_cell_word op m 40)(load_cell_word op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
unfold gas_cell at 1;rewrite Keep.
- change(gas_cell opened child 64=gas_cell z m 40);rewrite G64,<-(load_cell_word op m 40);unfold gas_cell;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp) _ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(state_frame p));rewrite Ep;exact Mx|].
split;[unfold active_child;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold gas_cell;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold heap_ptr_at;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(fresh_log_fields_memory_frame x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold gas_cell at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem open_site_pairs ws kb X input ctxt s0 k lower (z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start open_target z ->late_run lower open_target z ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
gas_cell z m 16=panSem.Word sender ->gas_cell z m 32=panSem.Word recipient ->
readable_key bs tx msg fence first z sender ->readable_key bs tx msg fence first z recipient ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok open_target z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R (Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:indexed_transfer_tables op bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold memory_globals;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop)) Open G ltac:(rewrite Me;exact Lower) Top)as(Switch & Te & J).
assert(Pass:preserves_reservations z p bs tx msg fence first).
{ exact(preserve_reservations_trans z op p _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:pinned_bundle cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(world_bundle cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(indexed_transfer_tables_same_data p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@memory_globals _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,readable_key bs tx msg fence first z key ->readable_key bs tx msg fence first entry key).
{ intros key K0;apply(readable_key_keep p entry);[intros Ow;apply owning_state_frame;exact(eq_sym Ep)|exact(readable_key_keep z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold active_child;rewrite <-Eg;exact Act) Fc ltac:(unfold gas_cell;rewrite <-Eme;exact Link) Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a [->|[->| ->]];apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End Qcr5.

Module Qcr6.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qdd QeL Qev QOu Qzt QaPd QaQ Qam Qaz.
Import Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qbk QTR QgL Qaz1 QaxC Qaz2 QaFN Qacd QM9.
Import Qas Qd6 Qo9 QbL QaE QbS QQU Qde Qax1 Qalc.
Import QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QaR Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT QaoZ.
Import Qaf QnL QaW QnT Qan QaI QaC Qa9 QGx QX8 Q66 Q0P.
Import Qax QaF2 Qa9G QPp Qajq Qbb7 Qtm Qk1 QadV Qbhe.
Import Qth QaL Qcv MessageFields Qat Qbz Qa5 QeC Qa6 QaF QaO Qqj Qg0.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm Qdc.
Import QfL QY Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import Qbg QaK Qak QIl Qrf Qpe QcZ Qab Qakw Qai QJ Qac.
Import Qalo Qaa QqI Qqc Qhr QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ Qa9F Qo2 QmZ Qll QaM QlT Qu7 Qqe.
Import QlQ QkV QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH.
Import Qqn QakR QasG Qp7 QqP QaXk.

Import QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH Qqn QakR QasG Qp7 QqP.
Import QbJm.
Import Qb6Q QbWI QbL1 QbOm QaXk Qbt8 Qbuf QbZY Qcr5.
Import Qbly.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(function_body guestFn_start_child).
Local Abbreviation message_site:=Qth.child_msg_site.
Theorem generic_slots (s x:S)c a ev empty:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach begin_generic s c x ->calls_here c(strlit "start_child")a ->
exists v,reached begin_generic s message_site v /\lreach message_site v c x /\same_slots call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off [144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in L;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N2)|].
assert(Local:has_word y0(strlit "empty")empty) by(unfold y0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame y0 y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qhf.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as Du.
change(lreach(Seq depth_test (snd depth_parts))u c x)in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N1)|].
destruct(success_depth_test _ _ Guard) as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du (seq_right_run _ _ _ _ Guard))as Dr.
change(reached begin_generic s(snd depth_parts)u)in Dr;rewrite S1 in L4,Dr.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr (dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=guest_table)by exact(path_code _ _ Code _ _ Dt).
destruct(lexical_marker w0 x (strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr") _ c a (strlit "start_child") C0 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=guest_table)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x (strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr") _ c a (strlit "start_child") C1 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key clear_at_call=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(framed_sound key clear_at_call Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes (v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->frame_record ev ->
lreach message_site v c x ->calls_here c(strlit "start_child")a ->
forall g0 n0,has_word v(strlit "gas")g0 ->has_word v(strlit "in_size")n0 ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 40=panSem.Word g0 /\gas_cell x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(lreach_reached _ _ _ _ L)as Visit.
unfold Qth.child_msg_site,begin_generic in L;rewrite actual_child_binding in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(child_message_globals en t fp sp val (proj1 M) Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(forwarded_argument v vs ls rt g0 G0 Args Fn)as G1.
pose proof(size_argument v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold has_word in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(constructed_child_endowment en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_payload_fields en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=guest_table ->has_word e(strlit "kind")(n2w 1) ->
(reached child_body e open_target(ordinary_entry e) ->pairs_ok open_target(ordinary_entry e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical [strlit "frame_start"] child_body e C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(calls_one_here _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(skip_create_prelude e K))in Run;injection Run as <-.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ In) Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs (g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->
(forall z m,reached begin_generic g open_target z ->generic_open g z m ev rec ->gas_cell z m 40=panSem.Word gas ->gas_cell z m 96=panSem.Word size ->pairs_ok open_target z) ->
pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical [strlit "start_child"] begin_generic g (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2) ltac:(rewrite Gv2;exact Ev) ltac:(rewrite Gv2;exact Sp) ltac:(rewrite Gv2;exact Fp) ltac:(exact(proj1(proj2(proj2(proj2 Ord))))) Side Fr Lv2 Here gas size
ltac:(unfold has_word;rewrite Slots2 by(left;reflexivity);exact Gas) ltac:(unfold has_word;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev) ltac:(rewrite Gv;exact Sp) ltac:(rewrite Gv;exact Fp) Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold has_word in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rv(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz) _ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(ordinary_entry e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(ordinary_entry e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(ordinary_entry e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ce|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold has_word,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold has_word;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply ordinary_aligned_cell;rewrite <-(proj2 Mx);exact Dm0. }
unfold ordered_arenas;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(quiet_arguments_at_binding g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold has_word;rewrite Slots by(unfold transfer_keys;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower (g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start begin_generic g ->late_run lower begin_generic g ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
pinned_bundle cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok begin_generic g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep) C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(reached_domain _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal) Cs Cr
(readable_key_keep g z _ _ _ _ _ sender Pass Sender)(readable_key_keep g z _ _ _ _ _ recipient Pass Recipient) C96 C40 Fit Cap).
Qed.
End Pins.
End Qcr6.

Module QcIK.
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

Import QWr QaFM Qc6 Qa02 QaNs QqI Qbs Qpb.
Import QbkH.
Import QbZx.

Import QmQ QK6 QaQP Qap2 Qa6.

Import QVw.
Import QTR.
Import Qahn QaeM QDk Qi0 Qb5 Qbg Qjo QmY QeH QbRW Qazl QX8 Qks Qll Qad Qae.
Import Qdv Q5Z QaeK QaB QkK.
Import Qqa QyM Qjp QlT Qtm QkA Qav QII QfE QbaX QXE Qqe.
Import QaZH QakX Qaw.
Import Q1L QaMA QaAs QaFQ QavH QpB Qja QaYl Qa3r Qa7w Qa9e QX9 Qqc.

Import Qa2g.
Import QbP Q9W QWh QfL QavG QaYh QxC QcZ QeJ Qa3s QaTa QaP5 Qmf Qar Qa7z.
Import QbEL QbA0 QbAW QbAX QbAV QbAU QbAZ QbAY QaAt QaoJ QaEz QzE Qbeg QaUQ QaYj QaOh QaCl QaBm Qaho QbTD QbN3.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.

Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QaU Qbf Qc5 Qdm Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67.
Import Qgy Qaf Qan QPa Qalc QgL QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QbN4 QaIl QadR Qalf QPp Qajq.
Import QbL Qbt6 QbEM QbTE QbTF Qhr QbkG QH2 Qarr QaAS QZz QPR QkV QdR QKG QbgK Qbt7 QbZy.
Import QaXk QZ QbE QiG Qjw Qao QhC QdM Qrw QasV Qbt Qbp Qag QO9 Qcu QqJ Qd8 QbfV QyS Qel Qbu QkY QdT Qe5 Qlc Ql1 QaJJ Qwx QaXH QaQR QlQ QbaK Qb7 QNK QJf Qaz3 QcaQ QcaP QbHj Qaae QaL Qct Qax QbD QhV QlU QaF2 QbJl Qcrx Qcf7.
Open Scope N_scope.
Import ListNotations.
Import Qaz3 QWr Qqu QcCm Qa9h QmM QaaO QbIh Qbp7 Qbep QbR1 QaQR QbvO QbqI Qc4W Qc4X.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,has_word g(strlit "gas")gas /\has_word g(strlit "in_size")size /\w2n size<=2^32 /\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:state_frame h=state_frame s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->access_view s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(access_view_data s s h ev rec(f_equal(@memory_globals _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:state_frame h=state_frame s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->
spendable s ev<=30000002 ->light_value_writes h(opcode_decl op)ev rec ->
(forall o node a0,calls_here node(strlit "get_account")a0 ->above_continuation(funds_setup op)h o ev rec node(strlit "get_account")a0) ->
lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(size_cut op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(site_size op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(pay_inputs pay v c x args b ls rt i j m n Shape(path_code _ _(proj1 Mh)_ _ (cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & Fv & _ & Gas & Len).
assert(Path':caller_path funds_mark tgt v(function_body(opcode_decl op))h).
{ replace funds_mark with(size_mark op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(light_value_funds s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_ & a0 & b0 & c0 & d0 & gas' & _ & Fv' & Paid).
rewrite Fv in Fv';injection Fv' as <-.
exists(saturated_operand i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(function_body(opcode_decl op))h ->
mapped s ->state_frame h=state_frame s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->
spendable s ev<=30000002 ->light_pricing_writes h(opcode_decl op)ev rec ->
lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(size_cut op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(site_size op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(pay_inputs pay v c x args b ls rt i j m n Shape(path_code _ _(proj1 Mh)_ _ (cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & _ & Fx & Gas & Len).
assert(Start:caller_path started_mark(started_site(function_body(opcode_decl op)))x(function_body(opcode_decl op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d & ->).
destruct(quiet_shape d)as(Cut & N1 & Free & _).
destruct(cut_state(calls_one[strlit "generic_call"])started_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(function_body(opcode_decl(quiet_op d)))_ h c x Cut Free
(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w & pre & In & Cp & _).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
- destruct d;exact Cp.
- exfalso;exact(no_call_reach _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path request_mark(request_site(reserve_tail(function_body(opcode_decl op))))y(function_body(opcode_decl op))h ->access_view s ev rec y /\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(light_priced_request s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V & P);split;[exact V|lia]. }
pose proof(quiet_call_gas start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(saturated_operand i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QcIK.

Module Qc6n.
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

Import QWr QaFM Qc6 Qa02 QaNs QqI Qbs Qpb.
Import QbkH.
Import QbZx.

Import QmQ QK6 QaQP Qap2 Qa6.

Import QVw.
Import QTR.
Import Qahn QaeM QDk Qi0 Qb5 Qbg Qjo QmY QeH Qbt QbRW Qazl QX8 Qks Qll Qad Qae.
Import Qdv Q5Z QaeK QaXH QaB QkK.
Import Qb7 Qqa QyM Qjp QlU QlT Qtm QkA Qav QII QaL QfE QbaX QXE Qqe.
Import QaZH QakX Qaw.
Import Q1L QaMA QaAs QaFQ QavH QpB Qja QaYl Qa3r Qa7w Qa9e QX9 Qqc.

Import Qa2g.
Import QbP Q9W QWh QfL QavG QaYh QxC QcZ QeJ Qa3s QaTa QaP5 Qmf Qar Qa7z.
Import QbEL QbA0 QbAW QbAX QbAV QbAU QbAZ QbAY QyS QaAt QaoJ QaEz QzE Qbu Qbeg QaUQ QaYj QaOh QaCl QaBm Qaho QbTD QbN3.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qcu Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv Qag QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.

Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import Qgy Qaf Qan QPa Qalc QgL QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QbN4 QaIl QadR Qalf QPp Qajq.
Import QbL Qbt6 QbEM QbTE QbTF Qhr QbkG QH2 Qarr QaAS QZz QPR QlQ QkV QdR Qbp QKG QaF2 QbgK Qbt7 QbZy.
Open Scope N_scope.
Import ListNotations.
Import QaZI QbDH Qbep Qaz3 QWr QkY QhV QbJl Qbuf QcIK.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem paid_pairs input ctxt s0 k lower(s u h:S) op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body(opcode_decl op))h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->state_frame h=state_frame s ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let builder:=BuilderKeyBuffer buf in
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->tx_links s tx ->
len_aligned s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start begin_generic g ->(forall r t,evaluate(begin_generic,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok begin_generic g) ->
pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
pose proof(pin_tables cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical [strlit "generic_call"](function_body f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(value_writer_sites input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>paid_record_writers o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(function_body f0)h begin_generic en)by exact(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached frame_dispatch_call s(function_body f0)h1 ->state_frame h1=state_frame s ->evaluate(before_mark funds_mark(function_body f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\indexed_transfer_tables pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq1:memory_globals h1=memory_globals s)as MG1.
assert(Ah:guest_arenas h1)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1) Fr Gap (executing_stack_data s h1 ev rec MG1 Ex) Before After
(buffer_data_transfer s h1 ev MG1 Buf) Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr (tx_links_frame s h1 tx Lk MG1(f_equal (@memaddrs 64 _)Eq1)(f_equal (@be 64 _)Eq1)) Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(paid_sender_result_cut input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op (path_mapped _ _ _ _ Ms Hit1) Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(pin_transfer cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables_cut input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):memory_globals en=memory_globals pre)as Same.

assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(reached_domain _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(executing_stack_data pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At) _ Aev Cur Em _ Sp Top _
(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables) _ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Rn)).
- unfold guest_arenas,arena_pointers;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qc6n.

Module QdK8.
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
Import Qazk QgL.
Import QFm QSr Qjm Qdc QE3 Qij Qdo QiN QyY Qaq Qdm Qct QcW Qtd QzT QGv QkB QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qum Qsq QT7.
Import QF6 QvV QPO.


Import QayO.
Import QacC.

Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import Qajq QPp QaIl QbcS.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import QiV QkC.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.



Import QbO.

Import QbM.
Import QzA Qdy QeD.
Import QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo QQ1 QW2 Qun Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb.
Import Qlb.
Import Qe6 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Import Qbn4 QaCv QPp Qajq.
Import QaEC QgL.
Import QmG Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import QH2 Qar.
Import Qaf5 Qgy QyN QtD Q65 QgU Qeg QzE QaY QbcT QbgK.
Import Qjo QWf Qc6 Qpb QbL Qhr Qbt7 QbJl Qbt8.
Open Scope N_scope.
Import QkY QhV QbEN Qbuf Qcr6 Qc6n.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached frame_dispatch_call s(function_body(opcode_decl op))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(chain_regions s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After (path_mapped _ _ _ _ M Site) Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(tx_links_of s _ _ _ _ _ _ _ _ _ _ _ _ Indexed) Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(chain_regions s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga (proj1(proj1(nested_frame_geometry _ _ _ Nest))) Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdK8.

Module QdK9.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qdd QeL Qev QOu Qzt QaPd QaQ Qam Qaz.
Import Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qbk QTR QgL Qaz1 QaxC Qaz2 QaFN Qacd QM9.
Import Qas Qd6 Qo9 QbL QaE QbS QQU Qde Qax1 Qalc.
Import QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QaR Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT QaoZ.
Import Qaf QnL QaW QnT Qan QaI QaC Qa9 QGx QX8 Q66 Q0P.
Import Qax QaF2 Qa9G QPp Qajq Qbb7 Qtm Qk1 QadV Qbhe.
Import Qth QaL Qcv MessageFields Qat Qbz Qa5 QeC Qa6 QaF QaO Qqj Qg0.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm Qdc.
Import QfL QY Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import Qbg QaK Qak QIl Qrf Qpe QcZ Qab Qakw Qai QJ Qac.
Import Qalo Qaa QqI Qqc Qhr QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ Qa9F Qo2 QmZ Qll QaM QlT Qu7 Qqe.
Import QlQ QkV QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH.
Import Qqn QakR QasG Qp7 QqP QaXk.

Import QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH Qqn QakR QasG Qp7 QqP.
Import QbJm.
Import Qc4Z Qcr6 Qb6Q QbWI QbL1 QbOm QaXk Qbt8 Qbuf QbZY Qcr5.
Import Qbly.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
gas_cell en msg 96=panSem.Word n ->gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(quiet_excludes_move_ether en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(quiet_excludes_emit_transfer_log en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->quiet_transfer z m ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm (flag & Flag & Q) Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R (Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm) _(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(frame_record_slot_domain p child Mp Fc 112 ltac:(lia) ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->quiet_generic_arguments g ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _ (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _) C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdK9.

Module QdLa.
Import byte.
Import QpU QaMy QaKI Qkj QaIR Qahm QaE8 Qmf Qvk QeX.
Import QbC Qbp Q6j Qahp QaDm QajI Qik QLr Qcd.
Import Qa7 Qdd QeL QOu Qzt QaPd Qam Qbv QtX QaBl.
Import QayP Qa7Q QaXj QaOx QcY Qi6 Qg8 Qqv Qjn.
Import Qko QGT QI5 QaDp Qbk Qaz1 QaxC Qaz2 QaFN Qacd.
Import QM9 QbL QQU Qax1 Qalc QaLu Qv9 QaLv QaLw.
Import QaKX QaLx QaR Qaad Qawx QaBv Qbx QaNh QaHX.
Import QIT QaoZ QnL QaW QnT Qan QaI QaC QGx QX8 Q66.
Import Q0P Qa9G Qbb7 Qtm Qk1 QadV Qbhe Qth Qcv MessageFields.
Import Qat Qa5 QeC Qa6 Qqj Qg0 Qa1 QaqU QWh QaDq Qadh.
Import QaLl QaBh QawR Qaho QfL Qnp QaLs Qaee QavG QaKP QaP3 QXd.
Import QIl Qrf Qpe Qakw Qalo QbQ Qawc QxR QawB QaxK QawC QawD Qa9F.
Import Qo2 QmZ QaM QlT Qu7 QkV QtZ Qrr Qr1 QWJ QEL.
Import QPh Qhb QkH Qqn QakR QasG Qp7 QbJm QbV QiC QahU.
Import QdS QgZ Q8Q Qaga QaL Qbu Qb5 Qgt Qbo QgY QaT.
Import QvL QbE Qe5 QaaO QUU QhH Q9O Qqe QTR QjH QWr QaFM.
Import QaAS QlU Qbg Qjo QLw Qa02 QKG Qazl QaNs QqI.
Import Qll Qbs Qpb.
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
Import Qazk QFm QSr Qij QyY Qtd QGv QaCo Qai7 Qaa0 Q9b.
Import Q9a Q6X Q9m QaYn Qum QF6 QvV QayO QacC.
Import QiF QhW Qhr QbcS Q9A Qsi QOg Qis Qw9.
Import QNx Q1Z QO1 QY4 QOm Qiz Qaw Qc6 QjL.
Import Qd9 QCx Qag QUB QZN QMs QDc Quf QHT Qpr.
Import Qm0 QPT QKX QZW Q1Y QSI Qqm QrU QqS Qkf.
Import QUI QQJ QMD QOf Q1q QNL QaH.
Import QN9 QMA Q4z Q2p Q4n QKp Q12 QO2.
Import QQd Q4M Qrx Qae Qaq Qqb Qip Q2o QIx Qvy.
Import Qsd Qa9 QiV QkC QaZ QgB Qc1 Qg1 QaB Qqp QbN Qa0.
Import QqZ QbJ QAb Qqo QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ QacB Qac3 QakW QaAv QazF QWH.
Import QEE QZK QahD Qax0 QaNx Q9k QIK Q9B QKo QR5.
Import QFn QZe QX2 QXM QXU Qaoa QaP Qaz QOl.
Import QWs QS5 QVU QaE QWp QWU QUA QSg QV3 QHQ QV2.
Import QWT QU QbO QbM QzA Qdy QeD QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO Qyx QIS Qad Qv8 QOS.
Import Qbi QHc QJe Qap QRc QsK QtH QnI QbD QJV QjJ.
Import QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4 QOP Qdn.
Import Qde QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV.
Import QE3 QiS QVM QCO QrB QOe QY QT Qah Qca Qd6 Qdb.
Import QeW Qff QfH Qo9 QZ QsG QpK QaK QxB QL8.
Import Qmz QCk QMm QbS Qa4 QcZ QaS Qyc.
Import Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm.
Import Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR.
Import Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN.
Import Qao Qau QoU QnY QzU Qs7 QSS QgQ Qav QQ1 QW2 Qun.
Import Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o QPU.
Import QPc Qol QUg QEA QAJ.
Import QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi.
Import Q9Y Q9Z Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw.
Import QSK QD0 QFc Qt9 QavM Qdk QPO Qaeg Qt6 QA6.
Import QxV Qay QdO QaIl QrX Qsc Qvz QFz QBu Qfb Qlb.
Import Qe6 QHI QdL Qbn3 Qblt Qbt4 QbiH Qbn4 QaCv.
Import QPp Qajq QaEC QgL QmG QWf Qh6 Qjm Qdc Qas.
Import QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai.
Import QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl.
Import QBZ QaQ QN QG QgK QT7 Q67 Qax QH2 Qar Qaf5 Qgy.
Import QyN QtD Q65 QgU Qeg QzE QaY QbgK QaxV QaXH QmM.
Import QmY Qcm Q5Z Qqc Qdo QaF2 QlQ QbeO QbcT.

Import QaXk Qbt8.
Open Scope N_scope.
Import ListNotations.
Import QbqI Qbuf QdK9 QcIK.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(function_body(opcode_decl(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(quiet_body b)h ->state_frame h=state_frame s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->calls_here c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:state_frame h=state_frame x)by(rewrite Eq;exact Begin).
assert(Dh:memory_globals h=memory_globals x)by exact(f_equal(@memory_globals _)Eh).
pose proof(executing_stack_data x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(executing_scratch_ptr h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(quiet_shape b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical [strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(lreach_reached _ _ _ _ L)as Ry.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=begin_generic)as ->.
{ rewrite(Qdb.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower begin_generic g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(begin_generic,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(generic_arenas input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:opcode_decl(quiet_op b)=guestFn_op_staticcall \/opcode_decl(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(opcode_decl(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(run_keeps_key _ _ (proj2 active_writer_table)(started_prefix(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:quiet_generic_arguments g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(handler_generic_arguments(quiet_op b)y vs begin_generic ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(installed_frame_words input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdLa.

Module QdLb.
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
Import Qazk QgL.
Import QFm QSr Qjm Qdc QE3 Qij Qdo QiN QyY Qaq Qdm Qct QcW Qtd QzT QGv QkB QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qum Qsq QT7.
Import QF6 QvV QPO.


Import QayO.
Import QacC.

Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import Qajq QPp QaIl QbcS.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import QiV QkC.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.



Import QbO.

Import QbM.
Import QzA Qdy QeD.
Import QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo QQ1 QW2 Qun Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb.
Import Qlb.
Import Qe6 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Import Qbn4 QaCv QPp Qajq.
Import QaEC QgL.
Import QmG Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import QH2 Qar.
Import Qaf5 Qgy QyN QtD Q65 QgU Qeg QzE QaY QbcT QbgK.
Import Qjo QWf Qc6 Qpb QbL Qhr Qbt7 QbJl Qbt8.
Open Scope N_scope.
Import QkY QhV QbEN Qbuf Qcr6 Qc6n.
Import QaU QbDG QbqI QcIK QdLa.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->eval s frame_opcode_fetch=Some(ValWord(n2w(quiet_op b))) ->
reached frame_dispatch_call s(function_body(opcode_decl(quiet_op b)))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(executing_stack_data x s ev rec(f_equal(@memory_globals _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(quiet_pricing_writes input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdLb.

Module QdLc.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qdd QeL Qev QOu Qzt QaPd QaQ Qam Qaz.
Import Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qbk QTR QgL Qaz1 QaxC Qaz2 QaFN Qacd QM9.
Import Qas Qd6 Qo9 QbL QaE QbS QQU Qde Qax1 Qalc.
Import QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QaR Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT QaoZ.
Import Qaf QnL QaW QnT Qan QaI QaC Qa9 QGx QX8 Q66 Q0P.
Import Qax QaF2 Qa9G QPp Qajq Qbb7 Qtm Qk1 QadV Qbhe.
Import Qth QaL Qcv MessageFields Qat Qbz Qa5 QeC Qa6 QaF QaO Qqj Qg0.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm Qdc.
Import QfL QY Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import Qbg QaK Qak QIl Qrf Qpe QcZ Qab Qakw Qai QJ Qac.
Import Qalo Qaa QqI Qqc Qhr QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ Qa9F Qo2 QmZ Qll QaM QlT Qu7 Qqe.
Import QlQ QkV QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH.
Import Qqn QakR QasG Qp7 QqP QaXk.

Import QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH Qqn QakR QasG Qp7 QqP.
Import QbJm.
Import Qb6Q QbWI QbL1 QbOm QaXk Qbt8 Qbuf QbZY Qcr5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaP QiC Qav QgZ Qiu Qbu Qay Qdy QaxV QzW Qnp QXd Qadh QaLl QaF2 Qbt6 Qcr6 Qc40.
Import Qbly.
 
Local Abbreviation creation_calls:=(calls_one[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]gc_rest2=Some creation_message /\
excludes_site(calls_one[strlit "start_child"])(fun _=>true)(before_mark message_mark gc_rest2)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(excluded_entry message_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry message_mark init_only)(functions guestAst)=true /\excludes_site message_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach gc_body g c x ->calls_here c(strlit "start_child")args ->
exists m,reached gc_body g gc_rest2 m /\lreach gc_rest2 m c x.
Proof.
intros L Here.
pose proof(calls_one_here[strlit "increment_nonce";strlit "start_child"] _ _ _ Here eq_refl)as Want.
pose proof(calls_one_here[strlit "start_child"] _ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_body gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest1 gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(lreach_seq_inv _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn [creation_actuals extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start gc_body g0 ->lower<=clock x ->
lreach gc_body g0 c x ->calls_here c(strlit "start_child")args ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(calls_one[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ g c x Cut Free
(calls_one_here[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold creation_message in Lv.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:guest_arenas v).
{ refine(paired_source_arena message_mark start v creation_message lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_code_field en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold creation_begin in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdLc.

Module QdLd.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbuf Qrw Qpm Qa4 QasV Qbt Qbp Qag.
Local Opaque evaluate guest_table guestAst.
Import QbZY QU Qaj QaF2 QPp Qcf7 QaL Qbu Q3u Qr1 QaM Qat.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq prologue_prefix prologue_dispatch.
Definition ca_body:=match prologue_dispatch with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(calls_one[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)after_msg) /\
prologue_dispatch=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some prologue_dispatch /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(excluded_entry dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E] end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(no_call_reach _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(gas_address_eval en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(calls_one_here[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg prologue_dispatch s c x
ltac:(vm_compute;reflexivity) Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(path_slots _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:has_word v(strlit "msg")msg).
{ unfold has_word;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v prologue_dispatch(eq(msg+n2w 104)%w)C _ (reached_trans _ _ _ _ _ _ R2 Rv) ltac:(vm_compute;reflexivity) _ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(lreach_dec_inv _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(increment_eval v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(lreach_if_inv _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(no_call_reach _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(no_call_reach _ _ _ _ _ _ In Here No).
Qed.
End QdLd.

Module QdLe.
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
Import Qaj QaT.
Import QaL2 QkH Qdo QbRJ QWJ QEL Qag Qbx.
Import QbaV.

Import Q0P Qaz1 QaxC Qaz2 QaFN Qacd Qjm Qdc QM9 QT Qah Qd6 Qdb Qo9 Qap QbL Qbg QaK QbS QcZ QQU Qaf QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QX8 Qhr Qad Qbs QaR.

Import QgL QTR.
Import QjH QWh QaCN QPa QfL Qas QY Qhb QU QalT Qaee QaFP QXd QaU QZ Qaq Qak QaE Qvm QPn QQ QaP4 Qab Qai QPh QJ Qde Qac Qax1 Qaqm QaMM Qalc QanI Qa01 QaOg Qalo Qaa QN Qqc QG QasG Qaz Qax QH2 QzE Qar QbkF.
Import Qa4C QbaC Qa9 QkV QlQ Qay Qan Qev QxC QaF2 Qbt6 Qa9F QcHw QcfX Qa9G QcfY QcfZ Qcf0 Qcf1 Qcrk QadR Qalf QPp Qajq Qaad QaoZ QdO Q66 QGx QaHX.
Open Scope N_scope.
Import ListNotations.
Import Qaru QbEM Qbuf QbZY Qcr5 QdLd.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower (a u w e:S) ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->QJ.entry_call w(strlit "start_child")sc_args p ls rt ->
(exists m,has_word w(strlit "cm")m /\gas_cell w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Entry (mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached sc_call w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaL2.create_args=Some vs)in A.
cbn[QaL2.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:has_word en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:has_word en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:has_word en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:has_word en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=ordinary_entry en0).
assert(Frame:state_frame s=state_frame w)by reflexivity.
assert(Seed:launch_index s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(prelude_frame_tables w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(created_key_keep w s _ _ _ _ _ _(preserve_reservations_frame w s b1 t1 msg f1 i1 Frame)R)].
- unfold has_word;rewrite Loc by discriminate;exact Mse.
- unfold has_word;rewrite Loc by discriminate;exact Fse. }
assert(Kind:has_word s(strlit "kind")(n2w 2)).
{ unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical [strlit "frame_start"](function_body guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(calls_one_here _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached frame_dispatch_call a child_prelude s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:creation_locals en0 z).
{ apply creation_init_locals;[exact Kie|].
pose proof Pre as Step1;change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:scalar_locals z(strlit "csnap"::resume_args)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold has_word;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent_cut input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(creation_prelude_bundle_cut cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
pose proof(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:has_word z(strlit "cm")m)by(unfold has_word;rewrite NamesS by auto;exact Cm).
assert(Kz0:has_word z(strlit "kind")(n2w 2))by(unfold has_word;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Lz))as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lz)Here En)as AtB.
assert(b=function_body guestFn_frame_start)as ->.
{ rewrite(Qdb.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell)) Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Lz)).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit (proj1 journal_globals_fixed));exact Journal. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite frame_slot_offset by lia;lia]. }
assert(ReadZ:readable_key bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:pinned_bundle cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(world_bundle cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:has_word s(strlit "cm")m0)by(unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:gas_cell entry m 104=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold gas_cell;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,gas_cell en1 q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(function_body guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite frame_slot_offset by lia;lia.
Qed.
End TrackCache.
End QdLe.

Module QdLf.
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
Import QTR.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qcu Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import QzE Qar.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv Qag QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import Qgy Qaf Qan QPa Qalc QgL QH2 QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QaF2 QbN4 QbEM QaIl QadR Qalf QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Import QcZ QbgK Qbuf QdLc QdLe Qav.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(creation_handler d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical [strlit "generic_create"](creation_handler d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(lreach_reached _ _ _ _ L)as Rc.
assert(b=gc_body)as ->.
{ rewrite(Qdb.entry_body caller _ _ _ _ _(path_code _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(creation_packet_prefix_at_cut root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(receipt_handler_sender_cut input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(creation_bundle_prefix_at_cut cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(account_snapshot_frame a pre en bs tx Eq Spre))].
refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(packet_reservations_trans a pre en _ _ _ _ _ _ Pass(packet_reservations_frame pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@memory_globals HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical [strlit "start_child"]gc_body en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(lreach_reached _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.declaration_base _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=sc_args)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdLf.

Module QdLg.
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
Import Qazk QgL.
Import QFm QSr Qjm Qdc QE3 Qij Qdo QiN QyY Qaq Qdm Qct QcW Qtd QzT QGv QkB QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qum Qsq QT7.
Import QF6 QvV QPO.


Import QayO.
Import QacC.

Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import Qajq QPp QaIl QbcS.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import QiV QkC.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.



Import QbO.

Import QbM.
Import QzA Qdy QeD.
Import QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo QQ1 QW2 Qun Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb.
Import Qlb.
Import Qe6 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Import Qbn4 QaCv QPp Qajq.
Import QaEC QgL.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import QH2 Qar.
Import Qaf5 Qgy QyN QtD Q65 QgU Qeg QzE QaY QbcT QbgK.
Open Scope N_scope.
Import Qbuf QdLf.
Import Qbly.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(creation_handler d)h ->state_frame h=state_frame s ->pairs_ok(creation_handler d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
assert(Same:gas_cell s ev 168=gas_cell s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:linked_slot s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(rebase_child_rows_to_runtime s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(chain_regions s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdLg.

Module QbgO.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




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
Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import Qe6 QiV QkC QcW Qdm.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.
Import Qas.

Import Qbf.
Import QbO.

Import QbM.
Import QzA Qax Qdy QeD.
Import QGN QFR QmG Qt8 Qeg Qqr QaU.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 QdL Qfr QbB Qc5 Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK Qct QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QJ Qac QmR Qco QuN QeS Qaa QaF QgK Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo Qak QQ1 QQ Qai QW2 QN Qun QG Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import panSem.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb Qak QQ.
Import Qlb.
Import QaU Qe6 Qbf Qc5 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Open Scope N_scope.
Import Qbn4 Qajq.
Import QrB QkY QhV QbD Qjo QbiH Qblt QbeO QHI Qa9 QaXk QPp QbqI QbcT QaCv Q67.
Import Qa3R Qc6m Qavq QbEX Qbuf Qc4U Qc4V QdK8 QdLb QdLg.
Import Qbly.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>ends_late 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(frame_dispatch_call,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):metered_head x ->state_frame s=state_frame x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold active_child in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(spendable_below_weight x ev credit Act Pot)as Low.
split;[apply(len_aligned_keep x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,cell_nat,gas_cell in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=function_body(opcode_decl op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ loop_head_targets metered_heads))).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets & Meters)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=function_body(opcode_decl(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ loop_head_targets metered_heads))).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets & Meters)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=creation_handler d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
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
Example round_closed:forallb(through_entry(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart frame_iteration=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>ends_late 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)frame_iteration h ->evaluate(frame_iteration,h)=(None,t) ->pairs_ok frame_iteration h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>ends_late 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(frame_dispatch_call,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ stopped_rounds All))).
intros input ctxt s0 r ((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(reached_iteration_prefix start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=guest_table)by exact(reach_code start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(through_calls(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)frame_iteration h pre_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=guest_table)by exact(reach_code h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(completed_opcode f k h y t c args (bodyof f) ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->pairs_funded frame_iteration s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(covered_late 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(raised_reached 3 _ _ _ _ At)(raised_run 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(raised_reached 3 _ _ _ _ He))as V.
exact V.
Qed.
End QbgO.

Module QdLh.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import Qyi Qhx Qhg Qa1 QL2 Q3P Q3D Qjh QadB QJY.
Import QdG QgF Qa5l QM1 QaV0 Q5H Qb6u QbED.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work modexp_table normal_lookup length_state.

Import QbcP QbJp.
Definition limits:=[4;8;16;32;64;128;256].
Definition lengths:=List.map (fun d=>snd(narrow_length d)) limits.
Example length_table:lengths=List.map(fun d=>[(strlit "digits_len",([top;(0,d)],(cost_len d,(0,d))))])limits.
Proof. vm_compute;reflexivity. Qed.
Definition small_plan (d:N):list step:=[
Row 600 "digits_len" [top;(0,d/2)];
Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,d*2);top]].
Definition price_plan:list step:=List.app QbcP.sharp_plan (List.flat_map small_plan (List.rev limits)).
Definition start_rows:=List.app (List.map QbJp.mod_row limits)[QbcP.mod_row].
Definition slim:state2:=List.fold_left (take trial_text) price_plan (modexp_table,start_rows).

Lemma narrow_fine F:List.Forall (row_fine F) start_rows.
Proof.
unfold start_rows,limits;cbn[List.map List.app].
constructor;[refine(mod_row_fine 4 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 0%nat xs []) length_table)|].
constructor;[refine(mod_row_fine 8 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 1%nat xs []) length_table)|].
constructor;[refine(mod_row_fine 16 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 2%nat xs []) length_table)|].
constructor;[refine(mod_row_fine 32 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 3%nat xs []) length_table)|].
constructor;[refine(mod_row_fine 64 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 4%nat xs []) length_table)|].
constructor;[refine(mod_row_fine 128 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 5%nat xs []) length_table)|].
constructor;[refine(mod_row_fine 256 ltac:(vm_compute;discriminate) _ F);exact(f_equal (fun xs=>List.nth 6%nat xs []) length_table)|].
constructor;[exact(QbcP.mod_row_fine F)|constructor].
Qed.
Lemma slim_ok F:good F slim.
Proof.
unfold slim;apply(plan_good F trial_text (trial_text_ok F)).
split;[exact(@Qa5l.modexp_table_sound F)|apply narrow_fine].
Qed.
End QdLh.

Module Qbbp.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qalg QxJ Qaor Q4N QacH Qamu Qac7 Q2a QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.

Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.


Import Qe6.

Import words.

Import Qaxl.
Import Qaub Qb6N QbZb Q5H QaV0 Qa3R QaV8.
Import QdLh QcH5.
 
Definition lean_rate:N:=16000000000000000.
Definition rows_fun:=mlstring ->list rng ->option (N*rng).
Definition least (A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some (if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root (start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->reached_row root start f args out.
Lemma least_holds {F} root (start:state 64 F) A B:holds root start A ->holds root start B ->holds root start (least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args) as [x|] eqn:X;destruct(B f args) as [y|] eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root (start:state 64 F) T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root (start:state 64 F):loops_reached root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known (upper_map round_given) sharp_rows.
Definition curves:rows_fun:=known bls_base curve_rows.
Definition digits:rows_fun:=least base_rows (known (fst slim) (snd slim)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100 [] p).
Definition run_body:prog 64:=function_body guestFn_run_precompile.
Lemma grown_paid {F} root (start:state 64 F) T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(tier_ok lean_rate T no_loops root start H (no_loops_hold root start) 100%nat p [] n s Q Re M Hp (knows_none F s)).
Qed.
Definition body_of (o:option (list (mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root (start:state 64 F) f p n:FLOOKUP guest_table f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n) ->rate_holds lean_rate root start (f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p) by exact(f_equal body_of (eq_trans (eq_sym D') D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root (start:state 64 F) T f p n:FLOOKUP guest_table f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->rate_holds lean_rate root start (f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D (grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list (mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list rate_row:=List.map (fun a=>(fst a,([],snd a))) grown_names.
Definition pair_row:rate_row:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:is_some (grown base_rows (function_body guestFn_pre_ecrecover)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:is_some (grown base_rows (function_body guestFn_pre_sha256)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:is_some (grown base_rows (function_body guestFn_pre_ripemd160)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:is_some (grown base_rows (function_body guestFn_pre_p256verify)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:is_some (grown curves (function_body guestFn_pre_bls_g1_msm)) 4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:is_some (grown curves (function_body guestFn_pre_bls_g2_msm)) 4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:is_some (grown curves (function_body guestFn_pre_bls_pairing)) 2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:is_some (grown digits (function_body guestFn_pre_modexp)) modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.


Lemma new_computed:is_some (walk lean_rate base_rows no_loops (pair_row::grown_rows) 200 [] run_body) pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP guest_table (strlit "pre_alt_bn128_pairing_check")=Some([],(function_body guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok (function_body guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP guest_table (strlit "pre_ecrecover")=Some([],(function_body guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP guest_table (strlit "pre_sha256")=Some([],(function_body guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP guest_table (strlit "pre_ripemd160")=Some([],(function_body guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP guest_table (strlit "pre_p256verify")=Some([],(function_body guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP guest_table (strlit "pre_bls_g1_msm")=Some([],(function_body guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP guest_table (strlit "pre_bls_g2_msm")=Some([],(function_body guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP guest_table (strlit "pre_bls_pairing")=Some([],(function_body guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP guest_table (strlit "pre_modexp")=Some([],(function_body guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) round_given.
Lemma base_hold:holds root start base_rows.
Proof. exact(rows_hold root start round_given Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves (known_ok F bls_base curve_rows bls_base_sound curve_rows_sound)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold (fine_rows root start _ _)).
assert(G:good F slim).
{ exact(slim_ok F). }
exact(known_ok F _ _ (proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall (rate_holds lean_rate root start) grown_rows.
Proof.
unfold grown_rows,grown_names;cbn [List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold (is_some_eq _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold (is_some_eq _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold (is_some_eq _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold (is_some_eq _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold (is_some_eq _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold (is_some_eq _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold (is_some_eq _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold (is_some_eq _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall (rate_holds lean_rate root start) R ->walk lean_rate base_rows no_loops R 200 [] run_body=Some n ->returns_paid lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold (no_loops_hold root start) Rs 200 run_body [] n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start pre_pair s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->returns_paid lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _ (List.Forall_cons _ _ grown_hold) (is_some_eq _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(at_flat lean_rate s _ _ pair_floor M H (few_pairs_work root start s Re M (V s Re M))).
Qed.
End Prices.
End Qbbp.

Module Qbbq.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Lemma pre_entry {F} root (start:state 64 F) n:
returns_paid lean_rate root start run_body n ->
rate_holds lean_rate root start (with_pre n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body) by exact(f_equal body_of (eq_trans (eq_sym D) QaqI.run_decl)). subst body.
exact(P s R M H).
Qed.
End Qbbq.

Module QbeT.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QU QaB Qc5 Qe6 QLk QaZ Qaq5 QaK2 QXN.
Import QatZ QaLH QaJE Qaxl.
Import Qavo.
Import Qav9 Qawa Qajp Qany.
Import QaQm QaPt Qapi QaLJ.
Import QaFj QaQn QaQo.
Import Qbbp.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Qbbq QaEO QasB.
Definition split_rows price m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 create_plan (hot_rows++seeded_rates lean_rate m [with_pre price]).
Lemma split_cost {F} root (start:state 64 F) m R n:
(forall f args out,known m sharp_rows f args=Some out ->reached_row root start f args out) ->
List.Forall (rate_holds lean_rate root start) R ->
paid_split lean_rate m R split_all=Some n ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid (paid_range lean_rate m R) split_all n a C Ia)as(j & Q & Le).
unfold paid_range in Q.
destruct(walk_ok lean_rate _ sharp_loops R root start A
(loops_hold root start) B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=upper_map marked_given in paid_split lean_rate m (split_rows price m) split_all.

Definition done_flat:N:=18729958545961705.
Definition done_select:N:=18729958545961836.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote (normal_lookup (upper_map marked_given)) [(dispatch_name,done_flat)] frame_step_select=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root (start:state 64 F) gs price q:
rate_holds lean_rate root start (with_pre price) ->
(let m:=upper_map gs in paid_split lean_rate m (split_rows price m) split_all=Some q) ->
List.Forall (given_on root start) gs ->
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _ (rows_hold _ _ _ G) _ Check).
unfold split_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold seeded_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 exit_plan [].
Definition exit_cost m:=walk lean_rate (known m sharp_rows) sharp_loops (exit_rows m) 200 [] frame_finish_select.

Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Import QaGy.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call (set_clock k s0) frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at lean_rate s frame_iteration price).
Theorem finished_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given done_pairs_hold) (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & Union) & E & Logs & Undo) s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKP.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKP.rate_of [(dispatch_name,done_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given pre_new done_flat (Qbbq.pre_entry _ _ _ (run_precompile_paid _ _ G (Pair s t At Run))) done_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(28+revert_exit_flat)) eq_refl _).
refine(exclusive_sequence _ s done_select revert_exit_flat _ (proj1 M) M H _ (N.le_refl _) _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End QbeT.

Module Qbxs.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QU QaB Qc5 Qe6 QLk QaZ Qaq5 QaK2 QXN.
Import QatZ QaLH QaJE Qaxl.
Import Qavo.
Import Qav9 Qawa Qajp Qany.
Import QaQm QaPt Qapi QaLJ.
Import QaFj QaQn QaQo.
Import Qbbp.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Qbbq QaEO QasB.
Import QbeT QaMV QaOz.
Definition restore_given:=List.app QaMV.new_given [(strlit "state_restore",undo_price)].
Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost (upper_map lower_given) with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Import QaGy.
Definition done_exit:=2+(1+(N.max (done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call (set_clock k s0) frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at lean_rate s frame_iteration price).
Theorem finished_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given done_pairs_hold) (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & Union) & E & Logs & Undo) s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKP.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKP.rate_of [(dispatch_name,done_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given pre_new done_flat (Qbbq.pre_entry _ _ _ (run_precompile_paid _ _ G (Pair s t At Run))) done_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(N.max (done_select+5) (28+revert_exit_flat))) eq_refl _).
refine(exclusive_sequence _ s done_select revert_exit_flat _ (proj1 M) M H (N.le_max_l _ _) (N.le_max_r _ _) _ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End Qbxs.

Module Qbn7.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import Qbbq.



Import Qaub.
 
Import QaZ5.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=upper_step trie_given (given_map trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match normal_lookup leaf_map (strlit "ws_account_leaf") with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:normal_lookup leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app marked_given [(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map (fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate (known (upper_map extras) sharp_rows) sharp_loops 100%nat [] (function_body guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:= fold_rates lean_rate (known (upper_map extras) sharp_rows) sharp_loops 200 names [(strlit "ws_get_account_optional",([top],66322741437990));with_pre pre_new].
End Qbn7.

Module Qb7a.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QU QaB Qc5 Qe6 QLk QaZ Qaq5 QaK2 QXN.
Import QatZ QaLH QaJE Qaxl.
Import Qavo.
Import Qav9 Qawa Qajp Qany.
Import QaQm QaPt Qapi QaLJ.
Import QaFj QaQn QaQo.
Import Qbbp.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 create_plan (hot_rows++round_rates lean_rate m).
Lemma split_cost {F} root (start:state 64 F) m R n:
(forall f args out,known m sharp_rows f args=Some out ->reached_row root start f args out) ->
List.Forall (rate_holds lean_rate root start) R ->
paid_split lean_rate m R split_all=Some n ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid (paid_range lean_rate m R) split_all n a C Ia)as(j & Q & Le).
unfold paid_range in Q.
destruct(walk_ok lean_rate _ sharp_loops R root start A
(loops_hold root start) B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=upper_map marked_given in paid_split lean_rate m (split_rows m) split_all.

Definition mark_flat:N:=3939428576834312937.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root (start:state 64 F) gs q:
(let m:=upper_map gs in paid_split lean_rate m (split_rows m) split_all=Some q) ->
List.Forall (given_on root start) gs ->
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _ (rows_hold _ _ _ G) _ Check).
unfold split_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(rates_hold _ _ _ _ G)].
Qed.
Definition exit_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 exit_plan [].
Definition exit_cost m:=walk lean_rate (known m sharp_rows) sharp_loops (exit_rows m) 200 [] frame_finish_select.

Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->covered_paid lean_rate frame_iteration revert_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ Given (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k ((G & Site & Union) & E & Logs & Undo) s At M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKP.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKP.rate_of [(dispatch_name,mark_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given mark_flat mark_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(mark_select+5)) eq_refl _).
refine(exclusive_sequence _ s mark_select revert_exit_flat _ (proj1 M) M H (N.le_refl _) _ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End Qb7a.

Module Qbxt.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QU QaB Qc5 Qe6 QLk QaZ Qaq5 QaK2 QXN.
Import QatZ QaLH QaJE Qaxl.
Import Qavo.
Import Qav9 Qawa Qajp Qany.
Import QaQm QaPt Qapi QaLJ.
Import QaFj QaQn QaQo.
Import Qbbp.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Import Qbbq QaEO QasB.
Import QbeT QaMV QaOz.

Import Qbxs Qfr QxJ QaGy.


Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,
reached QG.entry_call (set_clock k s0) frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->cleanup_step s t j ->
j+rate*room t<=price+rate*room s).
End Qbxt.

Module Qb7b.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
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
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.






Import Qanc QalZ Qaph.
Open Scope N_scope.
Import ListNotations.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaIk QatZ QKP.
Import QcrB QaRj.
Import Qbxr QbBa.
Import QbJs Qbxt Qcr1.
Import Qcr4 QaVa.
Theorem hot_frames_from rate cheap dear terminal middle high clean:
middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->
covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) rate middle) ->
cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) rate cheap) ->covered_paid rate frame_iteration terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call (set_clock k s0) frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid rate tx_body sys (function_body guestFn_run_frames) (ledger_total cheap dear terminal tx_credit (tx_credit+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup (covered_both _ _ Split (covered_both _ _ Med Cl)))(covered_both _ _ (covered_both _ _ (covered_both _ _ Dear Done) tx_frames_credit)
(covered_both _ _ covered_facts(covered_later _ 3(covered_both _ _ covered_facts covered_histories)))))).
intros input ctxt s0 k ((D & Rounds & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _) sys Top.
unfold start_setup in D;unfold start_facts in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(raised_premises input ctxt s0 (k+3) D Meter Checked)as Prem.
refine(ledger_run_frames _ _ call_bank cheap dear terminal rate _ _
(paid_inside rate _ _ tx_body sys frame_iteration terminal Top Row) _ _ _ _ _).
- intros s t n R;exact(Pay s t n (reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(Qcr4.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j (reached_trans _ _ _ _ _ _ Top R)).
+ intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H [K|K]];split;auto;left;lia.
+ intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t (reached_trans _ _ _ _ _ _ Top R) Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(call_bank_data s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(full_bank _ _ _ P L)_)));lia.
Qed.
End Qb7b.

Module QbZZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import Qbbq.



Import Qaub.
Import Qbn7.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges) quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QbZZ.

Module Qb7c.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import Qbbq.



Import Qaub.
Import Qbn7.


Local Opaque grow seeded_quote upper_map known fold_rates.
Import QaZ5.
Lemma leaf_given {F} root (start:state 64 F):
given_on root start (strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall (given_on root start) trie_given).
{ constructor;[refine(given_one _ _ "trie_lookup" _ _ _ (everywhere_reached _ _ _ _ (trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(upper_step_ok root start trie_given (given_map trie_given)(strlit "ws_account_leaf")
(given_env root start trie_given G) _ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root (start:state 64 F):
List.Forall (given_on root start) extras ->
rate_holds lean_rate root start (strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (rows_hold root start extras G) (loops_hold root start) 100%nat _ [] _ s fast_checked R M H (knows_none F s)).
Qed.
Import QbZZ Qbxr QbBa.
Import QbJs.
Theorem quick_given quick_price (checked:is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges) quick_price=true):given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) lean_rate quick_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(seeded_opcodes frame_iteration s account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges quick_price
Gm _ (is_some_eq _ _ checked) s t j (reached_root _ _) M Heap E W)).
unfold account_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ Gm)|apply loops_hold|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qb7c.

Module Qb7d.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import Qbbq.



Import Qaub.
Import Qbn7.
Definition quick_price:N:=Eval vm_compute in match seeded_quote account_rates lean_rate extras [84;85;240;245] paid_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: is_some(seeded_quote account_rates lean_rate extras [84;85;240;245] paid_ranges) quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qb7d.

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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import Qbbq.



Import Qaub.
Import Qbn7.


Local Opaque grow seeded_quote upper_map known fold_rates.
Import QaZ5.
Lemma leaf_given {F} root (start:state 64 F):
given_on root start (strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall (given_on root start) trie_given).
{ constructor;[refine(given_one _ _ "trie_lookup" _ _ _ (everywhere_reached _ _ _ _ (trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(upper_step_ok root start trie_given (given_map trie_given)(strlit "ws_account_leaf")
(given_env root start trie_given G) _ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root (start:state 64 F):
List.Forall (given_on root start) extras ->
rate_holds lean_rate root start (strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (rows_hold root start extras G) (loops_hold root start) 100%nat _ [] _ s fast_checked R M H (knows_none F s)).
Qed.
Theorem quick_given quick_price (checked:is_some(seeded_quote account_rates lean_rate extras [84;85;240;245] paid_ranges) quick_price=true):given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) lean_rate quick_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(seeded_opcodes frame_iteration s account_rates lean_rate extras [84;85;240;245] paid_ranges quick_price
Gm _ (is_some_eq _ _ checked) s t j (reached_root _ _) M Heap E W)).
unfold account_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ Gm)|apply loops_hold|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdMd.

Module Qcgy.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import QbeT QaMV QaOz.
Import Qbxs Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Import Qbbq.
Import Qaub.
Import Qbn7.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qbbp Qb7a Qbbq QbeT Qb7b QaRj QbZZ Qb7c Qbxs.
Import QaVa Qbxt.

Import Qbn7 Qb7d QbeT Qbxt.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import list.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.
Import words alignment.

Import SourceSemantics.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition quick_low:summary_map:=sharp_low|+(strlit"u256_divmod",quick_word)|+(strlit"u256_div",quick_quotient)|+(strlit"u256_mod",quick_mod)|+(strlit"u256_mulmod",quick_remainder)|+(strlit"u256_addmod",quick_remainder)|+(strlit"fn_mul",quick_field)|+(strlit"trie_lookup",QaZ5.trie_lookup_price).
Lemma quick_low_env F:@normal_env F (normal_lookup quick_low).
Proof.
unfold quick_low.
refine(put_name _ _ _ _ _);[|refine(named "trie_lookup" (function_body guestFn_trie_lookup) _ _ _);[vm_compute;reflexivity|exact(QaZ5.trie_lookup_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "fn_mul" (function_body guestFn_fn_mul) _ _ _);[vm_compute;reflexivity|exact(quick_field_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_addmod" (function_body guestFn_u256_addmod) _ _ _);[vm_compute;reflexivity|exact(quick_addmod_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_mulmod" (function_body guestFn_u256_mulmod) _ _ _);[vm_compute;reflexivity|exact(quick_mulmod_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_mod" (function_body guestFn_u256_mod) _ _ _);[vm_compute;reflexivity|exact(quick_mod_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_div" (function_body guestFn_u256_div) _ _ _);[vm_compute;reflexivity|exact(quick_quotient_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_divmod" (function_body guestFn_u256_divmod) _ _ _);[vm_compute;reflexivity|exact(quick_word_work F)]].
exact(@low_env F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");
Do(Row 400 "memeq" [top;top;(0,0)]);
Do(Row 400 "memeq" [top;top;(8,8)]);
Do(Row 400 "memeq" [top;top;(16,16)]);
Do(Row 400 "memeq" [top;top;(20,20)]);
Do(Row 400 "memeq" [top;top;(32,32)]);
Do(Row 400 "memeq" [top;top;(40,40)]);
Do(Row 400 "memeq" [top;top;(48,48)]);
Do(Row 400 "memeq" [top;top;(52,52)]);
Do(Row 400 "memeq" [top;top;(56,56)]);
Do(Sink 300 "memeq");
Do(Sink 300 "htab_has");
Do(Sink 300 "is_warm_address");
Do(Sink 300 "access_gas_cost");
Do(Sink 300 "trap_with");
Do(Sink 300 "alloc");
Do(Row 400 "memcpy" [top;top;(0,0)]);
Do(Row 400 "memcpy" [top;top;(1,1)]);
Do(Row 400 "memcpy" [top;top;(3,3)]);
Do(Row 400 "memcpy" [top;top;(8,8)]);
Do(Row 400 "memcpy" [top;top;(12,12)]);
Do(Row 400 "memcpy" [top;top;(20,20)]);
Do(Row 400 "memcpy" [top;top;(21,21)]);
Do(Row 400 "memcpy" [top;top;(24,24)]);
Do(Row 400 "memcpy" [top;top;(28,28)]);
Do(Row 400 "memcpy" [top;top;(32,32)]);
Do(Row 400 "memcpy" [top;top;(40,40)]);
Do(Row 400 "memcpy" [top;top;(44,44)]);
Do(Row 400 "memcpy" [top;top;(48,48)]);
Do(Row 400 "memcpy" [top;top;(52,52)]);
Do(Row 400 "memcpy" [top;top;(56,56)]);
Do(Row 400 "memcpy" [top;top;(64,64)]);
Do(Row 400 "memcpy" [top;top;(76,76)]);
Do(Row 400 "memcpy" [top;top;(80,80)]);
Do(Row 400 "memcpy" [top;top;(88,88)]);
Do(Row 400 "memcpy" [top;top;(96,96)]);
Do(Row 400 "memcpy" [top;top;(112,112)]);
Do(Row 400 "memcpy" [top;top;(144,144)]);
Do(Row 400 "memcpy" [top;top;(160,160)]);
Do(Row 400 "memcpy" [top;top;(184,184)]);
Do(Row 400 "memcpy" [top;top;(192,192)]);
Do(Sink 300 "memcpy");
Do(Sink 300 "htab_grow");
Do(Sink 300 "htab_new_node");
Do(Sink 300 "htab_new_leaf");
Do(Sink 300 "htab_first_diff");
Do(Sink 300 "htab_new_internal");
Do(Sink 300 "htab_set");
Do(Sink 300 "htab_get");
Do(Sink 300 "record_pre_state_read");
Do(Sink 300 "heap_mark");
Do(Row 400 "memzero" [top;(8,8)]);
Do(Row 400 "memzero" [top;(12,12)]);
Do(Row 400 "memzero" [top;(16,16)]);
Do(Row 400 "memzero" [top;(20,20)]);
Do(Row 400 "memzero" [top;(24,24)]);
Do(Row 400 "memzero" [top;(32,32)]);
Do(Row 400 "memzero" [top;(63,63)]);
Do(Row 400 "memzero" [top;(64,64)]);
Do(Row 400 "memzero" [top;(80,80)]);
Do(Row 400 "memzero" [top;(88,88)]);
Do(Row 400 "memzero" [top;(96,96)]);
Do(Row 400 "memzero" [top;(104,104)]);
Do(Row 400 "memzero" [top;(120,120)]);
Do(Row 400 "memzero" [top;(128,128)]);
Do(Row 400 "memzero" [top;(136,136)]);
Do(Row 400 "memzero" [top;(176,176)]);
Do(Row 400 "memzero" [top;(192,192)]);
Do(Row 400 "memzero" [top;(200,200)]);
Do(Row 400 "memzero" [top;(248,248)]);
Do(Row 400 "memzero" [top;(256,256)]);
Do(Row 400 "memzero" [top;(280,280)]);
Do(Sink 300 "memzero");
Do(Sink 300 "keccak_f1600");
Do(Sink 300 "keccak_absorb_block");
Do(Row 400 "keccak256" [top;(20,20);top]);
Do(Row 400 "keccak256" [top;(24,24);top]);
Do(Row 400 "keccak256" [top;(32,32);top]);
Do(Row 400 "keccak256" [top;(64,64);top]);
Do(Sink 300 "keccak256");
Do(Row 400 "key_to_nibbles" [top;(20,20);top]);
Do(Row 400 "key_to_nibbles" [top;(32,32);top]);
Do(Sink 300 "key_to_nibbles");
Do(Sink 300 "mpt_fail");
Do(Sink 300 "trie_walk");
Do(Sink 300 "trie_lookup");
Do(Sink 300 "heap_release");
Do(Sink 300 "ws_account_leaf");
Do(Sink 300 "rlp_fail");
Do(Sink 300 "rlp_read_length");
Do(Sink 300 "rlp_item_header");
Do(Sink 300 "scratch_mark");
Do(Sink 300 "scratch_release");
Do(Sink 300 "rlp_validate_items");
Do(Sink 300 "rlp_item_total");
Do(Sink 300 "rlp_list_count");
Do(Sink 300 "rlp_item");
Do(Sink 300 "rlp_decode_fully");
Do(Sink 300 "rlp_item_total_unchecked");
Do(Sink 300 "rlp_list_to_slices");
Do(Sink 300 "decode_account_from_leaf");
Do(Sink 300 "ws_get_account_optional");
Do(Sink 300 "get_pre_state_account_optional");
Do(Sink 300 "get_account_optional");
Do(Sink 300 "acct_new");
Do(Sink 300 "acct_empty");
Do(Sink 300 "get_account");
Do(Sink 300 "ws_storage_root_of");
Do(Sink 300 "ws_account_has_storage");
Do(Sink 300 "account_has_storage");
Do(Sink 300 "account_deployable");
Do(Sink 300 "acct_copy");
Do(Sink 300 "u256_is_zero");
Do(Sink 300 "acct_is_empty");
Do(Sink 300 "add_sat");
Do(Sink 300 "bswap64");
Do(Sink 300 "address_to_u256");
Do(Sink 300 "bit_length64");
Do(Sink 300 "be_top_bit");
Do(Sink 300 "block_env");
Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);
Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);
Do(Sink 300 "buffer_read");
Do(Sink 300 "calculate_blob_gas_price");
Do(Sink 300 "sk_make");
Do(Sink 300 "nodedb_lookup");
Do(Sink 300 "ws_get_code");
Do(Sink 300 "get_code");
Do(Sink 300 "ext_code_of");
Do(Sink 300 "is_valid_delegation");
Do(Sink 300 "calculate_delegation_cost");
Do(Sink 300 "calculate_message_call_gas");
Do(Sink 300 "ceil32");
Do(Sink 300 "charge_gas");
Do(Sink 300 "charge_state_gas");
Do(Sink 300 "sat_word");
Do(Sink 300 "words_of");
Do(Sink 300 "mul64x64");
Do(Sink 300 "memory_gas_cost");
Do(Sink 300 "extend_memory_cost1");
Do(Sink 300 "frame_mem_alloc");
Do(Sink 300 "extend_memory");
Do(Sink 300 "charge_with_memory");
Do(Sink 300 "check_gas");
Do(Sink 300 "scratch_alloc");
Do(Sink 300 "msg_new_scratch");
Do(Sink 300 "child_message");
Do(Sink 300 "code_imm");
Do(Sink 300 "compact_to_nibbles");
Do(Sink 300 "rlp_be_len");
Do(Sink 300 "rlp_put_be");
Do(Sink 300 "rlp_write_header");
Do(Sink 300 "rlp_encode_bytes");
Do(Sink 300 "rlp_encode_word");
Do(Sink 300 "rlp_header_len");
Do(Sink 300 "rlp_list_header_len");
Do(Sink 300 "rlp_encode_list_header");
Do(Sink 300 "compute_contract_address");
Do(Sink 300 "compute_create2_contract_address");
Do(Sink 300 "compute_jumpdests");
Do(Sink 300 "stack_pop");
Do(Sink 300 "pc_add");
Do(Sink 300 "copy_from_buffer");
Do(Sink 300 "jset");
Do(Sink 300 "set_account");
Do(Sink 300 "htab_item");
Do(Sink 300 "htab_del");
Do(Sink 300 "jdel");
Do(Sink 300 "destroy_storage");
Do(Sink 300 "destroy_account");
Do(Sink 300 "modify_state_commit");
Do(Sink 300 "set_code");
Do(Sink 300 "create_finish");
Do(Sink 300 "min");
Do(Sink 300 "credit_state_gas_refund");
Do(Sink 300 "decode_single");
Do(Sink 300 "decode_witness_to_mpt");
Do(Sink 300 "u256_to_digits");
Do(Sink 300 "digits_len");
Do(Sink 300 "digits_to_u256");
Do(Sink 300 "div64by32");
Do(Sink 300 "nlz32");
Do(Sink 300 "divmnu");
Do(Sink 300 "digits_divmod");
Do(Sink 300 "st_be32");
Do(Sink 300 "st_be64");
Do(Sink 300 "u256_to_be32");
Do(Sink 300 "lst_push");
Do(Sink 300 "log_append");
Do(Sink 300 "emit_transfer_log");
Do(Sink 300 "extend_memory_cost2");
Do(Sink 300 "state_restore");
Do(Sink 300 "refill_frame_state_gas");
Do(Sink 300 "frame_halt");
Do(Sink 300 "htab_truncate");
Do(Sink 300 "rollback_child_access");
Do(Sink 300 "incorporate_child_on_error");
Do(Sink 300 "set_retdata");
Do(Sink 300 "stack_push");
Do(Sink 300 "htab_union_into");
Do(Sink 300 "incorporate_child_on_success");
Do(Sink 300 "frame_mem_release");
Do(Sink 300 "frame_exception");
Do(Sink 300 "frame_mem_mark");
Do(Sink 300 "lst_new_scratch");
Do(Sink 300 "htab_new_scratch");
Do(Sink 300 "htab_count");
Do(Sink 300 "frame_new");
Do(Sink 300 "frame_open");
Do(Sink 300 "u256_lt");
Do(Sink 300 "u256_sub");
Do(Sink 300 "u256_add");
Do(Sink 300 "move_ether");
Do(Sink 300 "is_zero_bytes");
Do(Sink 300 "precompile_index");
Do(Sink 300 "state_snapshot");
Do(Sink 300 "mark_account_created");
Do(Sink 300 "increment_nonce");
Do(Sink 300 "warm_address");
Do(Sink 300 "is_account_alive");
Do(Sink 300 "stor_lookup");
Do(Sink 300 "ws_storage_trie");
Do(Sink 300 "ws_get_storage");
Do(Sink 300 "get_storage");
Do(Sink 300 "get_storage_original");
Do(Sink 300 "get_transient_storage");
Do(Sink 300 "htab_new");
Do(Sink 300 "is_valid_jumpdest");
Do(Sink 300 "is_warm_storage_key");
Do(Sink 300 "iso_horner_fp");
Do(Sink 300 "iso_horner_fp2");
Do(Sink 300 "iso_map_g1");
Do(Sink 300 "iso_map_g2");
Do(Sink 300 "swu_sqrt_division_fp2");
Do(Sink 300 "swu_g2");
Do(Sink 300 "map_fp2_to_g2");
Do(Sink 300 "swu_sqrt_division_fp");
Do(Sink 300 "swu_g1");
Do(Sink 300 "map_fp_to_g1");
Do(Sink 300 "max");
Do(Sink 300 "node_new_branch");
Do(Sink 300 "node_new_ext");
Do(Sink 300 "node_new_hashed");
Do(Sink 300 "node_new_leaf");
Do(Sink 300 "op_add");
Do(Sink 300 "u256_add_carry");
Do(Sink 300 "udivmod");
Do(Sink 300 "u256_divmod");
Do(Sink 300 "u256_mod");
Do(Sink 300 "u256_addmod");
Do(Sink 300 "op_addmod");
Do(Sink 300 "op_address");
Do(Sink 300 "op_and");
Do(Sink 300 "to_address_masked");
Do(Sink 300 "warm_after_charge");
Do(Sink 300 "op_balance");
Do(Sink 300 "op_basefee");
Do(Sink 300 "op_blobbasefee");
Do(Sink 300 "op_blobhash");
Do(Sink 300 "track_ancestor_access");
Do(Sink 300 "op_blockhash");
Do(Sink 300 "u256_limb");
Do(Sink 300 "u256_byte");
Do(Sink 300 "stack_push_word");
Do(Sink 300 "op_byte");
Do(Sink 300 "op_calldatacopy");
Do(Sink 300 "op_calldataload");
Do(Sink 300 "op_calldatasize");
Do(Sink 300 "op_caller");
Do(Sink 300 "op_callvalue");
Do(Sink 300 "op_chainid");
Do(Sink 300 "u256_bit_length");
Do(Sink 300 "op_clz");
Do(Sink 300 "op_codecopy");
Do(Sink 300 "op_codesize");
Do(Sink 300 "op_coinbase");
Do(Sink 300 "require_not_static");
Do(Sink 300 "op_stop");
Do(Sink 300 "u256_mul");
Do(Sink 300 "op_mul");
Do(Sink 300 "op_sub");
Do(Sink 300 "u256_div");
Do(Sink 300 "op_div");
Do(Sink 300 "u256_neg");
Do(Sink 300 "u256_abs");
Do(Sink 300 "u256_sdiv");
Do(Sink 300 "op_sdiv");
Do(Sink 300 "op_mod");
Do(Sink 300 "u256_smod");
Do(Sink 300 "op_smod");
Do(Sink 300 "u256_mul_full");
Do(Sink 300 "u256_mulmod");
Do(Sink 300 "op_mulmod");
Do(Sink 300 "u256_byte_length");
Do(Sink 300 "u256_bit");
Do(Sink 300 "u256_exp");
Do(Sink 300 "op_exp");
Do(Sink 300 "u256_shl");
Do(Sink 300 "u256_or");
Do(Sink 300 "u256_not");
Do(Sink 300 "u256_and");
Do(Sink 300 "u256_signextend");
Do(Sink 300 "op_signextend");
Do(Sink 300 "stack_push_bool");
Do(Sink 300 "op_lt");
Do(Sink 300 "u256_gt");
Do(Sink 300 "op_gt");
Do(Sink 300 "u256_slt");
Do(Sink 300 "op_slt");
Do(Sink 300 "u256_sgt");
Do(Sink 300 "op_sgt");
Do(Sink 300 "u256_eq");
Do(Sink 300 "op_eq");
Do(Sink 300 "op_iszero");
Do(Sink 300 "op_or");
Do(Sink 300 "op_xor");
Do(Sink 300 "op_not");
Do(Sink 300 "op_shl");
Do(Sink 300 "u256_shr");
Do(Sink 300 "op_shr");
Do(Sink 300 "u256_sar");
Do(Sink 300 "op_sar");
Do(Sink 300 "op_keccak");
Do(Sink 300 "op_origin");
Do(Sink 300 "op_gasprice");
Do(Sink 300 "op_extcodesize");
Do(Sink 300 "op_extcodecopy");
Do(Sink 300 "op_returndatasize");
Do(Sink 300 "op_returndatacopy");
Do(Sink 300 "op_extcodehash");
Do(Sink 300 "op_timestamp");
Do(Sink 300 "op_number");
Do(Sink 300 "op_prevrandao");
Do(Sink 300 "op_gaslimit");
Do(Sink 300 "op_selfbalance");
Do(Sink 300 "op_slotnum");
Do(Sink 300 "op_pop");
Do(Sink 300 "op_mload");
Do(Sink 300 "op_mstore");
Do(Sink 300 "op_mstore8");
Do(Sink 300 "warm_storage_key");
Do(Sink 300 "op_sload");
Do(Sink 300 "set_storage");
Do(Sink 300 "op_sstore");
Do(Sink 300 "op_jump");
Do(Sink 300 "op_jumpi");
Do(Sink 300 "op_pc");
Do(Sink 300 "op_msize");
Do(Sink 300 "op_gas");
Do(Sink 300 "op_jumpdest");
Do(Sink 300 "op_tload");
Do(Sink 300 "set_transient_storage");
Do(Sink 300 "op_tstore");
Do(Sink 300 "op_mcopy");
Do(Sink 300 "op_push");
Do(Sink 300 "op_dup");
Do(Sink 300 "stack_swap_positions");
Do(Sink 300 "op_swap");
Do(Sink 300 "op_log");
Do(Sink 300 "op_dupn");
Do(Sink 300 "op_swapn");
Do(Sink 300 "op_exchange");
Do(Sink 300 "op_return");
Do(Sink 300 "op_revert");
Do(Sink 300 "op_selfdestruct");
Do(Sink 300 "rmd_f");
Do(Sink 300 "rmd_k");
Do(Sink 300 "rmd_kp");
Do(Sink 300 "st_le32");
Do(Sink 300 "st_le64");
Do(Sink 300 "u256_fits_word");
Do(Sink 300 "u256_from_word")].

Definition fixed:state2:=List.fold_left(take_order trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply orders_good;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(sharp_rows_ok F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known upper_map all_loops with_insert.
Lemma fixed_rows_ok F:List.Forall (row_fine F) fixed_rows.
Proof. rewrite <-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows (P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(upper_map P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in with_insert(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall (given_on root start) P ->holds root start (op_rows P).
Proof.
intro G;exact(least_holds root start _ _ (rows_hold root start P G) (fine_rows root start _ (known_ok F _ _ (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:loops_reached root start op_loops.
Proof.
exact(fine_loops root start _ (with_insert_ok F _ (all_loops_ok F trial_text 40 _ _ (trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End Qcgy.

Module Qc6o.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.

Import QrR QsF QbcY Q1u QL6 QgF QdG QtW QL2 QbTk.
Import QaHE.

Import IRBackCapDecoderItems(span_rebase).
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices.
 
Definition read_cost:N:=340.
Definition short_read:spec:=fun vs w kx kr=>match vs with [_;panSem.Val (Word n)]=>w2n n<=8 /\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=440.
Definition header_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val (Word p);panSem.Val (Word len)]=>(forall k,k<=header_cost ->kx k) /\
forall h b f w' k,k<=header_cost ->byte_in p ->fits_item len h b ->(f=n2w 0 \/0<w2n h) ->kr (panSem.RStruct [ValWord h;ValWord b;ValWord f]) w' k
| _=>False end.
Lemma sub_op (a b:word 64):wordLang.word_op asm.Sub [a;b]=Some (a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first [progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with |- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c) end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP guest_table (strlit "rlp_fail")=Some([(strlit "code",One)],(function_body guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok (strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F [] 10 _ _ _ _ _ (specs_nil) fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as [|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP guest_table (strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading (n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,
l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n /\a<=80+30*w2n c.
Theorem read_ok:spec_ok (strlit "rlp_read_length") short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as (Le & Hx & Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in *;try solve[apply Hx;lia].
all:apply(open_loop (reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n (n2w 0:word 64)) with 0;lia|unfold after;change(w2n (n2w 0:word 64)) with 0;lia]]|].
all:intros l u a (p' & v & c & -> & Lc & La);reduce;visit;unfold after in *;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n (c+n2w 1)%w=w2n c+1) by(apply add_small;pose proof(below_wrap n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP guest_table (strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item_header,Comb [One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes (p len:word 64) w (kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) ->
(forall h b f w' k,k<=header_cost ->byte_in p ->fits_item len h b ->(f=n2w 0 \/0<w2n h) ->kr (panSem.RStruct [ValWord h;ValWord b;ValWord f]) w' k) ->
goes header_table 40 (function_body guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in *;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok (strlit "rlp_item_header") header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as [|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as (Hx & Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@fine_budget F statement_steps (function_body guestFn_rlp_item_header) header_cost.
Proof.
refine(goes_budget F header_table 40 _ [strlit "p";strlit "len"] _ header_table_ok _).
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
destruct a as [[a]|?|? ?];[destruct b as [[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in *;try lia.
Qed.
End Reads.

Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation work_at:=(@Qf4.work_at F).
 
Lemma set_price m f n:@normal_env F (normal_lookup m) ->(forall ps p sh,FLOOKUP guest_table f=Some(ps,(p,sh)) ->@fine_budget F statement_steps p n) ->
@normal_env F (normal_lookup (m |+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold normal_lookup in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _) as [<-|D];[injection P as <-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0 |+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@normal_env F (normal_lookup walk_table).
Proof. apply set_price;[exact(affine_prices_sound 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _ <- _;exact(header_price F)]. Qed.
Definition walk_step:N:=573.
Example walk_step_checked:match normal_quote (normal_lookup walk_table) (snd validator_loop) with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@fine_budget F statement_steps (snd validator_loop) walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(normal_quote (normal_lookup walk_table) (snd validator_loop)) as [n|] eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _ (normal_quote_sound _ walk_table_ok _ _ E s r t k M Run Nt W) Q).
Qed.

Lemma handled_call_args dst tag key h f args price handler (s:state 64 F):mapped s ->
(forall vs p ls ret,OPT_MMAP (eval s) args=Some vs ->lookup_code guest_table f vs=Some(p,(ls,ret)) ->work_at (set_locals ls (dec_clock s)) p price) ->
@fine_budget F statement_steps h handler ->
work_at s (panLang.Call (Some(dst,Some(tag,(key,h)))) f args) (statement_steps (panLang.Call (Some(dst,Some(tag,(key,h)))) f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia].
rewrite (proj1 M) in W,E;destruct (lookup_code guest_table f vs) as [[body [ls ret]]|] eqn:L;[|injection W as <-;lia].
destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (paid vs body ls ret eq_refl L res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m=tag));[destruct (FLOOKUP (eshapes s) m) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local key v)|]|];try solve [injection W as <-;lia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (catch entry _ _ _ mid E good H) end. injection W as <-;lia.
Qed.
Lemma bound_call_args key sh f args tail a b (s:state 64 F):mapped s ->
(forall vs p ls ret,OPT_MMAP (eval s) args=Some vs ->lookup_code guest_table f vs=Some(p,(ls,ret)) ->work_at (set_locals ls (dec_clock s)) p a) ->
(forall v (u:state 64 F),mapped u ->work_at (set_var key v (set_locals (locals s) u)) tail b) ->
work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia].
rewrite (proj1 M) in W,E;destruct (lookup_code guest_table f vs) as [[body [ls ret]]|] eqn:L;[|injection W as <-;lia].
destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (call vs body ls ret eq_refl L res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (cont _ u mid o final z T good H) end.
injection W as <-;lia.
Qed.
Lemma validate_lookup:FLOOKUP guest_table (strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_validate_items,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma walker_lookup:FLOOKUP guest_table (strlit "_rlp_validate_items_body")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_body f (vs:list (panSem.v 64)) p ls ret ps q sh:lookup_code guest_table f vs=Some(p,(ls,ret)) ->FLOOKUP guest_table f=Some(ps,(q,sh)) ->p=q /\ls=FEMPTY |++ ZIP (map fst ps,vs).
Proof. intros L D;unfold lookup_code in L;rewrite D in L;match type of L with (if ?b then _ else _)=_=>destruct b;[injection L as <- <- _;split;reflexivity|discriminate L] end. Qed.
Definition validate_steps size:N:=674+1154*size.
Theorem validate_work (s:state 64 F) p len:mapped s ->has_word s (strlit "p") p ->has_word s (strlit "len") len ->
work_at s (function_body guestFn_rlp_validate_items) (validate_steps (domain_span (w2n p) 0 (w2n len))).
Proof.
intros M P L;set(size:=domain_span (w2n p) 0 (w2n len)).
cbn [function_body guestFn_rlp_validate_items body].
match goal with |- work_at _ (DecCall ?key ?sh ?f ?args (Dec ?k1 ?s1 ?e1 (Seq ?c ?d))) _ =>
assert(W:work_at s (DecCall key sh f args (Dec k1 s1 e1 (Seq c d))) (statement_steps (DecCall key sh f args (Dec k1 s1 e1 (Seq c d)))+(2+((1+operand_steps e1)+(1+((statement_steps c+(walk_cost walk_step size+10))+10)))))) end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _ [] (function_body guestFn_scratch_mark) One Look ltac:(vm_compute;reflexivity)) as [-> _].
intros r t k;exact(normal_quote_sound (normal_lookup release_table) release_table_sound (function_body guestFn_scratch_mark) 2 eq_refl (set_locals ls (dec_clock s)) r t k M).
- intros v u Mu r t k E ok W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate (Seq ?p0 ?q0,?entry)=_=>refine(sequence_work_at p0 q0 _ 10 entry Mu _ _ _ _ _ U G H) end.
+ apply handled_call_args;[exact Mu| |].
* intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup) as [-> ->].
cbn [OPT_MMAP eval lookup_kvar] in Args;cbn [set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold has_word in P,L;change(OPT_MMAP (fun x=>x) [FLOOKUP (locals s) (strlit "p");FLOOKUP (locals s) (strlit "len")]=Some vs) in Args;rewrite P,L in Args;injection Args as <-.
apply(walk_entry_work walk_step _ p len walk_step_price);[exact Mu|reflexivity|reflexivity].
* apply(normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "RlpErr")) 10);vm_compute;reflexivity.
+ eapply(normal_quote_sound (normal_lookup release_table) release_table_sound _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K) as Le;unfold validate_steps,walk_cost,walk_step in *;unfold statement_steps in Le;cbn [operand_steps List.fold_right] in Le;lia.
Qed.
Theorem validate_ok:spec_ok (strlit "rlp_validate_items") (priced (fun vs=>match vs with [panSem.Val (Word p);panSem.Val (Word len)]=>validate_steps (domain_span (w2n p) 0 (w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply priced_ok.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as <- <- <-.
destruct vs as [|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold has_word;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh [Hx Hr] r t k E Nt K.
destruct r as [[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|exact(Hr _ _ _ I)].
Qed.
 
Definition total_base:N:=470.
Definition total_rate:N:=1154.
Definition total_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val (Word p);panSem.Val (Word len)]=>(forall k,k<=total_base+total_rate*domain_span (w2n p) 0 (w2n len) ->kx k) /\
forall t w' k,byte_in p ->1<=w2n t ->w2n t<=w2n len ->k<=total_base+total_rate*domain_span (w2n p) 0 (w2n t) ->kr (ValWord t) w' k
| _=>False end.
Lemma total_lookup:FLOOKUP guest_table (strlit "rlp_item_total")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced (fun vs=>match vs with [panSem.Val (Word p);panSem.Val (Word len)]=>validate_steps (domain_span (w2n p) 0 (w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
Lemma el_values (a b c:panSem.v 64):EL 0 [a;b;c]=a /\EL 1 [a;b;c]=b /\EL 2 [a;b;c]=c.
Proof. repeat split. Qed.


Ltac fields:=repeat match goal with |- context [EL 0 [?a;?b;?c]]=>rewrite (proj1 (el_values a b c)) | |- context [EL 1 [?a;?b;?c]]=>rewrite (proj1 (proj2 (el_values a b c))) | |- context [EL 2 [?a;?b;?c]]=>rewrite (proj2 (proj2 (el_values a b c))) end.
Ltac see:=repeat first [progress visit|progress unfold priced|progress fields].
Lemma item_span (p len h b:word 64):fits_item len h b ->
w2n (h+b)%w=w2n h+w2n b /\1<=w2n h+w2n b /\w2n h+w2n b<=w2n len /\
domain_span (w2n (p+h)%w) 0 (w2n b)<=domain_span (w2n p) 0 (w2n h+w2n b) /\domain_span (w2n p) 0 (w2n h+w2n b)<=domain_span (w2n p) 0 (w2n len).
Proof.
intros [A B];pose proof(below_wrap len);pose proof(below_wrap p);split;[apply sum_value;lia|split;[lia|split;[exact B|split]]].
- eapply N.le_trans;[apply span_rebase;unfold wrap in *;lia|apply span_mono;lia].
- apply span_mono;lia.
Qed.
Lemma item_first (p len h b:word 64):fits_item len h b ->byte_in p ->0<w2n h ->
domain_span (w2n (p+h)%w) 0 (w2n b)+1<=domain_span (w2n p) 0 (w2n h+w2n b).
Proof.
intros [A B] In Pos;pose proof(below_wrap len);pose proof(below_wrap p).
pose proof(span_rebase p h (w2n b) ltac:(unfold wrap in *;lia)) as Re.
pose proof(span_byte p (n2w 0) ltac:(rewrite (proj1 WORD_ADD_0);exact In)) as First;change(w2n (n2w 0:word 64)) with 0 in First.
pose proof(span_join (w2n p) 0 1 (w2n h+w2n b) ltac:(lia) ltac:(lia)) as J.
pose proof(span_mono (w2n p) (w2n h) (w2n h+w2n b) 1 (w2n h+w2n b) ltac:(lia) ltac:(lia)) as K.
change(0+1) with 1 in *;lia.
Qed.
Theorem total_ok:spec_ok (strlit "rlp_item_total") total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as [|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as (Hx & Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in *;try solve[apply Hx;lia].
all:try match goal with Fit:fits_item _ ?h ?b,In:byte_in _,Fl:_ \/0<w2n ?h |- _=>pose proof(fun P=>item_first p len h b Fit In P) end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h -> _ |- _=>destruct Fl as [Fl|Fl];[|specialize(K Fl)] end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0 |- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:fits_item _ ?h ?b |- _=>destruct(item_span p len h b Fit) as (E & A & B & C & D) end;try solve[apply Hx;lia].
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
 
Definition count_base:N:=560.
Definition count_rate:N:=1644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val (Word p);panSem.Val (Word len)]=>(forall k,k<=count_steps (domain_span (w2n p) 0 (w2n len)) ->kx k) /\
forall n w' k,w2n n<=domain_span (w2n p) 0 (w2n len) ->k<=count_steps (domain_span (w2n p) 0 (w2n len)) ->kr (ValWord n) w' k
| _=>True end.
Lemma count_lookup:FLOOKUP guest_table (strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting (p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,
l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n o<=w2n len /\w2n c<=domain_span (w2n p) 0 (w2n o) /\a<=20+count_rate*domain_span (w2n p) 0 (w2n o).
Lemma count_round (p len o t c:word 64):byte_in (p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n (len-o)%w ->w2n c<=domain_span (w2n p) 0 (w2n o) ->
w2n (o+t)%w=w2n o+w2n t /\w2n o+w2n t<=w2n len /\w2n (c+n2w 1)%w<=w2n c+1 /\
domain_span (w2n p) 0 (w2n o)+1<=domain_span (w2n p) 0 (w2n o+w2n t) /\
domain_span (w2n p) 0 (w2n o)+domain_span (w2n (p+o)%w) 0 (w2n t)<=domain_span (w2n p) 0 (w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(below_wrap len);pose proof(below_wrap p).
assert(E:w2n (o+t)%w=w2n o+w2n t) by(apply sum_value;lia).
pose proof(span_byte p o B);pose proof(span_rebase p o (w2n t) ltac:(unfold wrap in *;lia)).
pose proof(span_join (w2n p) 0 (w2n o) (w2n o+w2n t) ltac:(lia) ltac:(lia)).
pose proof(span_mono (w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t) ltac:(lia) ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(sum_cases c (n2w 1)) as S1;rewrite literal_value in S1 by (unfold wrap;lia);lia.
Qed.
Theorem count_goes (p len:word 64) w (kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
count_spec [ValWord p;ValWord len] w kx kr ->
goes count_table 20 (function_body guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros (Hx & Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in *;try solve[apply Hx;lia].
apply(open_loop (counting p len)).
{ exists (n2w 0),(n2w 0);split;[reflexivity|];change(w2n (n2w 0:word 64)) with 0;split;[lia|split;lia]. }
intros l u a (c & o & -> & Lo & Lc & La);pose proof(span_mono (w2n p) 0 (w2n o) 0 (w2n len) ltac:(lia) Lo);unfold count_rate in *;reduce;unfold total_spec;see;unfold after in *;tests.
all:unfold count_base,total_base,total_rate in *.
all:try match goal with B:byte_in _,T1:1<=w2n ?t,T2:w2n ?t<=_ |- _=>destruct(count_round p len o t c B ltac:(assumption) T1 T2 Lc) as (E & A & C & D & G);pose proof(span_mono (w2n p) 0 (w2n o+w2n t) 0 (w2n len) ltac:(lia) A) end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(span_rebase p o (w2n (len-o)%w)) as R;pose proof(below_wrap p);pose proof(below_wrap len);rewrite sub_value in * by lia;
specialize(R ltac:(unfold wrap in *;lia));pose proof(span_join (w2n p) 0 (w2n o) (w2n o+(w2n len-w2n o)) ltac:(lia) ltac:(lia)) as J;
replace(w2n o+(w2n len-w2n o)) with (w2n len) in * by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok (strlit "rlp_list_count") count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as [|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End Qc6o.

Module QbZ0.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import QWv QHW QrL QDt QyH.
Import Q5g.
Import QrR QsF QgF QdG QL2 QaHE.
Import Qc6o.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices.

 
Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with [panSem.Val (Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP guest_table (strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(function_body guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok (strlit "rlp_item_total_unchecked") slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _ (header_table_ok F) slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as [|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as (Hx & Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in *;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example room_checked:match normal_lookup (affine_prices 0) (strlit "alloc") with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP guest_table (strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok (strlit "alloc") (cost_only room_cost).
Proof.
apply(cost_only_ok F _ _ _ _ _ alloc_lookup);pose proof room_checked as Q;destruct(normal_lookup (affine_prices 0) (strlit "alloc")) as [n|] eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _ (affine_prices_sound 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W) Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",cost_only room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps domain_size.
Lemma count_all (p len:word 64) k:k<=count_steps (domain_span (w2n p) 0 (w2n len)) ->k<=count_steps domain_size.
Proof. pose proof(span_all (w2n p) (w2n len) (below_wrap p) (N.lt_le_incl _ _ (below_wrap len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first [progress visit|progress unfold count_spec,slot_spec,cost_only,priced].
Theorem item_price:@fine_budget F statement_steps (function_body guestFn_rlp_item) item_cost.
Proof.
refine(goes_budget F list_table 60 _ [strlit "p";strlit "len"] _ list_table_ok _).
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
destruct a as [[a]|?|? ?];[destruct b as [[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in *;
try match goal with K:_<=count_steps _ |- _=>apply count_all in K end;try solve[unfold count_steps,count_base in *;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@fine_budget F statement_steps (function_body guestFn_rlp_list_count) (count_steps domain_size).
Proof.
refine(goes_budget F (count_table) 20 _ [strlit "p";strlit "len"] _ (count_table_ok F) _).
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
destruct a as [[a]|?|? ?];[destruct b as [[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,domain_size in *;try lia.
all:match goal with |- goes _ _ (While _ _) ?l _ ?a0 _ _ _ _=>apply(open_loop (fun l' _ a'=>l'=l /\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]] end;
repeat match goal with x:panSem.v 64 |- _=>destruct x as [[?]|?|? ?] end;reduce;look;unfold after in *;lia.
Qed.
Definition decode_table:=affine_prices 0 |+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@normal_env F (normal_lookup decode_table).
Proof.
apply set_price;[exact(affine_prices_sound 0)|intros ps p sh D].
assert(Q:FLOOKUP guest_table (strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb [One;One;One;One]))) by(vm_compute;reflexivity).
rewrite Q in D;injection D as _ <- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match normal_quote (normal_lookup decode_table) (function_body guestFn_rlp_decode_fully) with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@fine_budget F statement_steps (function_body guestFn_rlp_decode_fully) decode_cost.
Proof.
pose proof decode_checked as Q;destruct(normal_quote _ _) as [n|] eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _ (normal_quote_sound _ decode_table_ok _ _ E s r t k M Run Nt W) Q).
Qed.
End Items.
Eval vm_compute in (count_steps domain_size,item_cost,decode_cost).
End QbZ0.

Module QcIL.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import QbeT QaMV QaOz.
Import Qbxs Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Import Qbbq.
Import Qaub.
Import Qbn7.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qbbp Qb7a Qbbq QbeT Qb7b QaRj QbZZ Qb7c Qbxs.
Import QaVa Qbxt.

Import Qbn7 Qb7d QbeT Qbxt.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import Qcgy Qbn6 QbqU QbZX.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition entry_facts (ps:list (varname*shape)):zenv:=List.map (fun p=>((fst p,None),Wd)) ps.
Definition all_words (ps:list (varname*shape)):bool:=List.forallb (fun p=>match snd p with One=>true|_=>false end) ps.
Definition fully_new:N:=Eval vm_compute in QbZ0.decode_cost.
Definition flat_spec:mlstring ->spec:=let m:=fst fixed in fun f=>(if name_eqb f (strlit "rlp_decode_fully") then Some fully_new else normal_lookup m f,None).
Definition put_spec f z (G:mlstring ->spec):mlstring ->spec:=fun g=>if name_eqb g f then (None,Some z) else G g.
Definition walked G J B f:bool:=match FLOOKUP guest_table f with Some (ps,(b,_))=>andb (all_words ps) (match zw G J B 100 (entry_facts ps) (Some 0) b with Some _=>true|None=>false end)|None=>false end.
Definition zstep:N:=51200000000000.
Definition zbody:N:=51200000100000.
Definition zmpt:N:=51200000200000.
Definition znode:N:=51200000300000.
Definition G1:=put_spec (strlit "_decode_step") zstep flat_spec.
Definition G2:=put_spec (strlit "_decode_witness_node_body") zbody G1.
Definition G3:=put_spec (strlit "_decode_witness_node_mpt") zmpt G2.
Definition mode_is c:key*fact:=((strlit "mode",None),K (n2w c)).
Definition loop_cut:list zenv:=List.app (List.map (fun c=>[((strlit "top",None),NZ);((strlit "go",None),NZ);mode_is c]) [0;1;2]) [[((strlit "result",None),NZ);mode_is 0]].
Eval vm_compute in (normal_lookup (fst fixed) (strlit "rlp_decode_fully"),normal_lookup (fst fixed) (strlit "scratch_release"),normal_lookup (fst fixed) (strlit "mpt_fail"),normal_lookup (fst fixed) (strlit "scratch_mark")).
Lemma step_checked:walked flat_spec [] zstep (strlit "_decode_step")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma body_checked:walked G1 loop_cut zbody (strlit "_decode_witness_node_body")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma mpt_checked:walked G2 [] zmpt (strlit "_decode_witness_node_mpt")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma node_checked:walked G3 [] znode (strlit "_decode_witness_node")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate guest_table source_work fixed zw.
Section Specs.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma zip_value ns:forall (vs:list (panSem.v 64)) (m:finite_map.fmap mlstring (panSem.v 64)) x v,FLOOKUP (m |++ ZIP (ns,vs)) x=Some v ->List.In v vs \/FLOOKUP m x=Some v.
Proof.
induction ns as [|n ns IH];intros vs m x v Q;[destruct vs;right;exact Q|].
destruct vs as [|w vs];[right;exact Q|].
change(FLOOKUP ((m |+ (n,w)) |++ ZIP (ns,vs)) x=Some v)in Q.
destruct(IH _ _ _ _ Q)as[I0|L];[left;right;exact I0|rewrite FLOOKUP_UPDATE in L;destruct(decide _);[injection L as ->;left;left;reflexivity|right;exact L]].
Qed.
Lemma entry_holds ps (vs:list (panSem.v 64)) s:locals s=FEMPTY |++ ZIP (List.map fst ps,vs) ->List.Forall2 (fun p v=>snd p=shape_of v) ps vs ->all_words ps=true ->holds (entry_facts ps) s.
Proof.
intros L Sh W k f v I0 E;unfold entry_facts in I0;apply List.in_map_iff in I0 as([x sh] & [= <- <-] & _).
cbn [kexp eval] in E;rewrite L in E.
destruct(zip_value _ _ _ _ _ E)as[Iv|Bad];[|rewrite FLOOKUP_EMPTY in Bad;discriminate Bad].
assert(One0:shape_of v=One).
{ clear -Sh W Iv;unfold all_words in W;induction Sh as [|p w ps vs P _ IH];[destruct Iv|].
cbn [List.forallb] in W;apply andb_true_iff in W as [W1 W2];destruct Iv as[->|Iv];[rewrite <-P;destruct(snd p);[reflexivity|discriminate W1..]|exact(IH W2 Iv)]. }
destruct v as[[w]| |];try discriminate One0;exists w;reflexivity.
Qed.
Lemma flat_ok f:@spec_ok F f (flat_spec f).
Proof.
intros ps body rt D vs s r t k M _ _ E Nt W;split;[|intros z v Q;discriminate Q].
intros n Q;unfold flat_spec in Q;cbn [fst] in Q;destruct(name_eqb_spec f (strlit "rlp_decode_fully")) as [->|_].
- injection Q as <-.
assert(Dc:FLOOKUP guest_table (strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_decode_fully,Comb [One;One;One;One]))) by(vm_compute;reflexivity).
rewrite Dc in D;injection D as _ <- _;exact(QbZ0.decode_price F s r t k M E Nt W).
- exact(proj1(fixed_good F) f _ _ _ _ D Q s r t k M E Nt W).
Qed.
Lemma walked_ok G J B f:(forall g,@spec_ok F g (G g)) ->walked G J B f=true ->@spec_ok F f (None,Some B).
Proof.
intros Gs Q ps body rt D vs s r t k M L Sh E Nt W;split;[intros n X;discriminate X|].
intros z v [= <-] -> Z;unfold walked in Q;rewrite D in Q;apply andb_true_iff in Q as [Wo Q].
destruct(zw _ _ _ _ _ _ body)as[out|] eqn:Zw;[|discriminate Q].
destruct(zw_ok G J B Gs 100%nat body _ _ _ s _ t k Zw M (entry_holds ps vs s L Sh Wo) E Nt W Z)as(x & [= <-] & Le);exact Le.
Qed.
Lemma put_ok f z G:(forall g,@spec_ok F g (G g)) ->@spec_ok F f (None,Some z) ->forall g,@spec_ok F g (put_spec f z G g).
Proof. intros Gs S0 g;unfold put_spec;destruct(name_eqb_spec g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g (G1 g).
Proof. exact(put_ok _ _ _ flat_ok (walked_ok _ _ _ _ flat_ok step_checked)). Qed.
Lemma G2_ok:forall g,@spec_ok F g (G2 g).
Proof. exact(put_ok _ _ _ G1_ok (walked_ok _ _ _ _ G1_ok body_checked)). Qed.
Lemma G3_ok:forall g,@spec_ok F g (G3 g).
Proof. exact(put_ok _ _ _ G2_ok (walked_ok _ _ _ _ G2_ok mpt_checked)). Qed.
Theorem node_zero:@spec_ok F (strlit "_decode_witness_node") (None,Some znode).
Proof. exact(walked_ok _ _ _ _ G3_ok node_checked). Qed.
End Specs.
End QcIL.

Module Qc6p.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Import words.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.

Import Qaie Qhx QrR Qq0 QagP.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.

Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import QbeT QaMV QaOz.
Import Qbxs Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Import Qbbq.
Import Qaub.
Import Qbn7.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qbbp Qb7a Qbbq QbeT Qb7b QaRj QbZZ Qb7c Qbxs.
Import QaVa Qbxt.

Import Qbn7 Qb7d QbeT Qbxt.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qcgy.

Import Qayo.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition none_called (f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb (fun g=>name_eqb f g) names.
Fixpoint quiet (p:prog 64):bool:=match p with
| Seq a b|If _ a b=>quiet a && quiet b
| While _ a|Dec _ _ _ a=>quiet a
| DecCall _ _ f _ a=>listed f && quiet a
| panLang.Call (Some (_,Some (_,(_,h)))) f _=>listed f && quiet h
| panLang.Call _ f _=>listed f
| panLang.Break|panLang.Continue=>true
| _=>QaKm.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees (p:prog 64):list mlstring:=match p with
| Seq a b|If _ a b=>List.app (callees a) (callees b)
| While _ a|Dec _ _ _ a=>callees a
| DecCall _ _ f _ a=>f::callees a
| panLang.Call (Some (_,Some (_,(_,h)))) f _=>f::callees h
| panLang.Call _ f _=>[f]
| _=>[] end.
Fixpoint gather n (seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with []=>seen|f::r=>if listed seen f then gather n seen r else
gather n (f::seen) (match FLOOKUP guest_table f with Some (_,(b,_))=>List.app (callees b) r|None=>r end) end end.
Definition quiet_of:=gather 2000 [] [strlit "_decode_witness_node"].
Definition quiet_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter (fun f=>match FLOOKUP guest_table f with Some (_,(b,_))=>negb (quiet quiet_names b)|None=>true end) quiet_names.
Eval vm_compute in (List.length quiet_names,loud).
Lemma quiet_checked:List.forallb (fun f=>match FLOOKUP guest_table f with Some (_,(b,_))=>quiet quiet_names b|None=>true end) quiet_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma node_listed:listed quiet_names (strlit "_decode_witness_node")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table quiet_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed quiet_names f=true ->FLOOKUP guest_table f=Some (ps,(b,sh)) ->quiet quiet_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as (g & Ig & Q);destruct(name_eqb_spec f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _) quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f (vs:list (panSem.v 64)) b ls rt:listed quiet_names f=true ->lookup_code guest_table f vs=Some (b,(ls,rt)) ->quiet quiet_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP guest_table f)as[[ps[q sh]]|] eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as <- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaKm.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some (Exception evm_tag v),t).
Proof. intros Q M;refine(@QaKm.avoids_exception_sound evm_tag none_called _ F p Q s t v (proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet quiet_names p=true ->evaluate(p,s)=(Some (Exception evm_tag v),t) ->False.
Proof.
induction n as [n IHn] using (well_founded_induction N.lt_wf_0);intro p;induction p as [|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;
try solve[rewrite evaluate_eqn in E;cbn [evaluate_body] in E;discriminate E];
try solve[exact(leaf_quiet _ s t w Q M E)];cbn [quiet] in Q.
-   rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u] eqn:R;injection E as -> _;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|] u] eqn:R.
+ injection E as -> _;exact(IHp1 _ _ _ Ck M A R).
+ pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (mapped_preserved _ _ _ _ R M) B E).
-   apply andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (dec_clock s))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some (Exception evm_tag w),t) ->False) by(intro X;exact(IHn (clock u) ltac:(lia) (While e p) u t w ltac:(lia) Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> -> _;exact(IHn (clock s-1) ltac:(lia) p (dec_clock s) u w (N.le_refl _) M Q R).
-  
assert(Lf:listed quiet_names f=true) by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M) in E;destruct(lookup_code _ _ _)as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (set_locals ls (dec_clock s)))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (set_locals ls (dec_clock s))))as Mu.
pose proof(fun x y z=>IHn (clock s-1) ltac:(lia) b (set_locals ls (dec_clock s)) x y z M (looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct o as[[[[k x]|] h]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
+ destruct o as[[d [[tag [x h]]|]]|].
* destruct(bool_decide(_=tag)) eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
apply andb_true_iff in Q as [_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn (clock u) ltac:(lia) h en t w (N.le_refl _) Mu Qh E) end.
-- injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
* injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
* injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
-   apply andb_true_iff in Q as [Lf Qp];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M) in E;destruct(lookup_code _ _ _)as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (set_locals ls (dec_clock s)))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (set_locals ls (dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+ destruct(andb _ _) in E;[|discriminate E];destruct(evaluate(p,_))as[r z] eqn:T;injection E as -> _;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn [set_var set_locals clock];lia.
+ injection E as -> -> _;exact(IHn (clock s-1) ltac:(lia) b (set_locals ls (dec_clock s)) u _ (N.le_refl _) M (looked _ _ _ _ _ Lf L) R).
Qed.
Theorem called_quiet f ps b sh s t v:listed quiet_names f=true ->FLOOKUP guest_table f=Some (ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some (Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok (clock s) b s t v (N.le_refl _) M (listed_quiet _ _ _ _ L D) E). Qed.
End Sound.
End Qc6p.

Module QdLi.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import QsF QbcY Q1u QL6 QgF QdG QtW QL2 QaHE QbTk.
Import IRBackCapDecoderItems QOx QMF QbJw Qac QrR QDt QaLE.
Import Qc5l QcH6.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices ordinaryDomain.

 
Definition quiet_equal (n:N):N:=match n with 0=>57|_=>short_equal n end.
Definition still_cost:N:=120.
Definition three_cells (w:world) (node node':word 64):Prop:=ordinaryDomain node /\ordinaryDomain (node+n2w 40)%w /\ordinaryDomain (node+n2w 48)%w /\
word_at w node=n2w 2 /\word_at w (node+n2w 40)%w=n2w 0 /\word_at w (node+n2w 48)%w=node'.
Section Walk.
Variable F:Type.
Lemma quiet_nonzero n:n<>0 ->quiet_equal n=short_equal n.
Proof. destruct n;[intro H;contradiction H;reflexivity|reflexivity]. Qed.
Theorem quiet_price:@spec_ok F (strlit "memeq") (priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>quiet_equal (w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ (specs_nil) memeq_lookup eq_refl).
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.

destruct(N.eq_dec (w2n n) 0) as [Z|Nz].
2:{ rewrite (quiet_nonzero _ Nz) in *;apply memeq_goes;intros;[apply Hx|apply Hr;[|exact I]];unfold memeq_steps,memeq_base,memeq_rate,short_equal in *;lia. }
replace n with (n2w 0:word 64) in * by(rewrite <-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in *;change(quiet_equal 0) with 57 in *.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with |- goes _ _ (While _ _) ?l _ ?c _ _ _ _=>
apply(open_loop(fun e _ k=>e=l /\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal (n2w 0) (n2w _) then _ else _)<>_ |- _=>apply H;reflexivity end.
Qed.
Lemma memeq_only:read_only (fun _=>false) (function_body guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma memeq_reads s t r:code s=guest_table ->evaluate(function_body guestFn_memeq,s)=(r,t) ->memory t=memory s /\globals t=@globals 64 F s.
Proof.
intros C E;split.
- exact(read_only_observation (fun u:state 64 F=>memory u) (fun _=>false) ltac:(intros f Q;discriminate Q) _ memeq_only s t r C E).
- exact(read_only_observation (fun u:state 64 F=>globals u) (fun _=>false) ltac:(intros f Q;discriminate Q) _ memeq_only s t r C E).
Qed.
Definition quiet_spec:spec:=fun vs w kx kr=>match vs with [_;_;panSem.Val (Word n)]=>(forall k,k<=quiet_equal (w2n n) ->kx k) /\forall v k,k<=quiet_equal (w2n n) ->kr v w k|_=>False end.
Theorem quiet_ok:@spec_ok F (strlit "memeq") quiet_spec.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
assert(B:body=function_body guestFn_memeq) by(rewrite memeq_lookup in D;injection D as _ <- _;reflexivity).
destruct vs as [|a [|b [|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as [Hx Hr].
pose proof(quiet_price ps body sh D s w _ (fun j=>j<=quiet_equal (w2n n)) (fun _ _ j=>j<=quiet_equal (w2n n)) M W L Sh (conj (fun j Q=>Q) (fun _ _ j Q _=>Q)) r t k E Nt K) as Q.
destruct r as [[]|];try exact(Hx _ Q).
destruct Q as (w' & _ & Q);exists w;split;[|exact(Hr _ _ Q)].
subst body;destruct(memeq_reads s t _ (proj1 M) E) as [E1 E2];destruct W as [W1 W2];split;[rewrite E1;exact W1|intro x;rewrite E2;apply W2].
Qed.
Definition node_table:specs:=[(strlit "memeq",quiet_spec);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact quiet_ok|apply specs_cons;[exact(mpt_fail_ok F)|apply specs_nil]]. Qed.
Lemma quiet_short n:quiet_equal n<=short_equal n.
Proof. unfold quiet_equal,short_equal;destruct n;lia. Qed.
 
Lemma thin_goes pos node nibs n w:w2n pos<=w2n n ->
goes node_table 40 walk_body (walking pos node nibs n) w 0 (fun k=>k<=walk_round (w2n n)) (fun _ _ k=>k<=walk_round (w2n n))
(fun l _ k=>k<=walk_round (w2n n) /\ordinaryDomain node /\exists pos' node',l=walking pos' node' nibs n /\w2n pos'<=w2n n /\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos /\k<=still_cost /\three_cells w node node')) (fun _ _ k=>k<=walk_round (w2n n)).
Proof.
intro Le;unfold walk_body,walking;cbn [snd trie_loop function_body guestFn_trie_walk panLang.body];open_step;unfold node_table,quiet_spec;look.
all:unfold after,walk_round in *;tests.
all:try match goal with K:_<=quiet_equal (w2n ?x) |- _=>
assert(w2n x<=w2n n) by (first[match goal with Q:x=(_-_)%w |- _=>rewrite Q,sub_value by exact Le;lia end
|match goal with Q:w2n x<=w2n (_-_)%w |- _=>rewrite sub_value in Q by exact Le;lia end]);
idtac end.
all:try match goal with K:_<=quiet_equal ?x |- _=>pose proof(quiet_short x);unfold short_equal in * end.
all:try lia.
all:repeat match goal with H:context [(?a+n2w 0)%w] |- _=>rewrite (proj1 WORD_ADD_0) in H end;try assumption.
- match goal with Q:w2n ?x<=w2n (_-_)%w |- _=>rewrite sub_value in Q by exact Le end;pose proof(below_wrap n).
eexists _,_;split;[reflexivity|];rewrite sum_value by lia;split;[lia|].
destruct(N.eq_dec (w2n (word_at w (node+n2w 40)%w)) 0) as [Zl|Nz].
+ right;assert(Zw:word_at w (node+n2w 40)%w=n2w 0) by(rewrite <-Zl;symmetry;apply n2w_w2n).
split;[rewrite Zw;apply WORD_ADD_0|split;[rewrite Zl in *;cbn [quiet_equal] in *;unfold still_cost;lia|unfold three_cells;repeat split;assumption]].
+ left;lia.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n) by (intro Q;match goal with H:pos<>n |- _=>apply H end;rewrite <-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(below_wrap n);rewrite add_small by lia;split;[lia|left;lia].
Qed.
Lemma thin_facts (s t:state 64 F) w pos node nibs n r k:mapped s ->world_is s w ->env_is s (walking pos node nibs n) ->w2n pos<=w2n n ->
evaluate(walk_body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps walk_body s=Some k ->
k<=walk_round (w2n n) /\(r=None ->ordinaryDomain node /\exists pos' node',env_is t (walking pos' node' nibs n) /\w2n pos'<=w2n n /\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos /\k<=still_cost /\three_cells w node node')).
Proof.
intros M W0 E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok walk_body s _ _ 0 _ _ _ _ M E W0 (thin_goes pos node nibs n w Le) r t k Run Nt K) as Out;rewrite N.add_0_l in Out.
destruct r as [[]|];cbn [outcome] in Out;try contradiction;try(split;[exact Out|discriminate]);
[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & El & _ & Q & D & p' & n' & -> & B)];
try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QdLi.

Module Qc6q.
Import Base.
Import panLang.
Import panSem.
Import Qa3N Qhx QaO.
Import List.
Import ListNotations.
Open Scope N_scope.
 
Section Walk.
Context {F X:Type} (charge:prog 64->N) (p:prog 64) (frame:X->state 64 F) (good marked:X->Prop)
(terminal edge:N) (progress:X->N).
Local Definition at_frame x fuel := set_clock fuel (frame x).
Variable advance : forall x fuel r t k, good x ->
evaluate(p,at_frame x fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_frame x fuel)=Some k ->
k+progress x<=terminal \/ exists y fuel' h, good y /\ fuel'<fuel /\
evaluate(p,at_frame y fuel')=(r,t) /\ source_work charge p (at_frame y fuel')=Some h /\
(k+progress x<=h+progress y \/ marked x /\ k+progress x<=edge+h+progress y).
Theorem marked_walk fuel x r t k : good x ->
evaluate(p,at_frame x fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_frame x fuel)=Some k ->
exists path:list X,List.NoDup path /\ (forall y,List.In y path ->marked y) /\ k+progress x<=terminal+edge*N.of_nat (List.length path).
Proof.
intros small run ok work.
assert (trace:forall f x h,good x -> evaluate(p,at_frame x f)=(r,t) ->
source_work charge p (at_frame x f)=Some h -> exists path:list X,List.NoDup path /\
(forall y,List.In y path -> marked y /\ exists n,n<=f /\ evaluate(p,at_frame y n)=(r,t)) /\
h+progress x<=terminal+edge*N.of_nat (List.length path)).
{ clear x k small run work;induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct (advance x f r t h fits E ok W) as [stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists [];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct (IH f' lt y j ys next grade) as (path & unique & seen & cost).
destruct spent as [free|[mark paid]].
+ exists path;split;[exact unique|split;[|lia]].
intros a prev;destruct(seen a prev) as [m (n & nf & visit)];split;[exact m|exists n;split;[lia|exact visit]].
+ exists (x::path);split.
* constructor;[|exact unique]. intro twice. destruct (seen x twice) as [_ (n & nf & again)].
apply ok. eapply (clock_cycle p (at_frame x f) n r t);[cbn;lia|exact E|exact again].
* split.
-- intros a [<-|prev];[split;[exact mark|exists f;split;[lia|exact E]]|].
destruct(seen a prev) as [m (n & nf & visit)];split;[exact m|exists n;split;[lia|exact visit]].
-- cbn [List.length];rewrite Nat2N.inj_succ;nia. }
destruct (trace fuel x k small run work) as (path & unique & seen & cost).
exists path;split;[exact unique|split;[intros y Y;exact(proj1(seen y Y))|exact cost]].
Qed.
End Walk.
 
Lemma three_fold {A0 B0:Type} (f1 f2 f3:A0->B0) (path:list A0) (all:list B0):List.NoDup path ->
(forall x y,List.In x path ->List.In y path ->f1 x=f1 y ->x=y) ->
(forall x y,List.In x path ->List.In y path ->f2 x=f2 y ->x=y) ->
(forall x y,List.In x path ->List.In y path ->f3 x=f3 y ->x=y) ->
(forall x y,List.In x path ->List.In y path ->f1 x<>f2 y /\ f1 x<>f3 y /\ f2 x<>f3 y) ->
(forall x,List.In x path ->List.In (f1 x) all /\ List.In (f2 x) all /\ List.In (f3 x) all) ->
3*N.of_nat (List.length path)<=N.of_nat (List.length all).
Proof.
intros U I1 I2 I3 D A.
assert(One:forall f:A0->B0,(forall x y,List.In x path ->List.In y path ->f x=f y ->x=y) ->List.NoDup (List.map f path)).
{ intros f I;clear -U I;induction path as [|x r IH];[constructor|cbn [List.map];inversion U as [|? ? N R];subst;constructor].
- intro Q;apply List.in_map_iff in Q as (y & E & Y);apply N;rewrite <-(I y x (or_intror Y) (or_introl eq_refl) E);exact Y.
- apply IH;[exact R|intros a b Ia Ib;apply I;right;assumption]. }
assert(Two:List.NoDup (List.app (List.map f1 path) (List.app (List.map f2 path) (List.map f3 path)))).
{ apply List.NoDup_app;[exact(One f1 I1)|apply List.NoDup_app;[exact(One f2 I2)|exact(One f3 I3)|]|].
- intros y Y Z;apply List.in_map_iff in Y as (a & <- & Ia);apply List.in_map_iff in Z as (b & E & Ib);exact(proj2(proj2(D a b Ia Ib)) (eq_sym E)).
- intros y Y Z;apply List.in_map_iff in Y as (a & <- & Ia);apply List.in_app_iff in Z as [Z|Z];apply List.in_map_iff in Z as (b & E & Ib).
+ exact(proj1(D a b Ia Ib) (eq_sym E)).
+ exact(proj1(proj2(D a b Ia Ib)) (eq_sym E)). }
assert(Inc:List.incl (List.app (List.map f1 path) (List.app (List.map f2 path) (List.map f3 path))) all).
{ intros y Y;rewrite !List.in_app_iff in Y;destruct Y as [Y|[Y|Y]];apply List.in_map_iff in Y as (a & <- & Ia);apply(A a Ia). }
pose proof(List.NoDup_incl_length Two Inc) as Le;rewrite !List.length_app,!List.length_map in Le;lia.
Qed.
End Qc6q.

Module QcIM.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import QsF QbcY Q1u QL6 QgF QdG QtW QL2 QaHE QbTk.
Import IRBackCapDecoderItems QOx QMF QbJw Qac QrR QDt QaLE.
Import QdLi Qc6q.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices ordinaryDomain.

Import Qcgl QcH6.
Section Walk.
Variable F:Type.
 
Definition placed (s:state 64 F) pos node:=assign_pair walk_node walk_pos (ValWord pos) (ValWord node) s.
Lemma placed_env s pos node nibs n:env_is s [(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is (placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,assign_pair in *;cbn [set_var set_locals locals] in U;rewrite !FLOOKUP_UPDATE in U.
cbn [assoc] in A;change walk_node with (strlit "node") in U;change walk_pos with (strlit "pos") in U.
destruct(name_eqb_spec x (strlit "pos")) as [->|P];[destruct(decide _) as [Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(name_eqb_spec x (strlit "node")) as [->|N0];[destruct(decide _);congruence|].
destruct(decide _) as [Q|_];[congruence|];destruct(decide _) as [Q|_];[congruence|].
exact(E x v u A U).
Qed.
Lemma some_eq (a b:N):Some a=Some b ->a=b.
Proof. congruence. Qed.
Section Loop.
Variable s:state 64 F.
Variables (nibs:panSem.v 64) (n:word 64).
Definition W0:world:={|wm:=memory s;wg:=FLOOKUP (globals s)|}.
Hypothesis M:mapped s.
Hypothesis E:env_is s [(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While walk_guard walk_body).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f (placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work statement_steps loop (set_clock f (placed s pos node))=Some k ->
k<=8+P \/ordinaryDomain node /\exists pos' node' f' h,w2n pos'<=L /\f'<f /\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\
source_work statement_steps loop (set_clock f' (placed s pos' node'))=Some h /\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos /\k<=still_cost+4+h /\three_cells W0 node node').
Proof.
intros Le Run Nt W;set(st:=set_clock f (placed s pos node)) in *.
change (statement_steps loop) with 4 in *.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
change (statement_steps loop) with 4 in W.
destruct(eval st walk_guard) as [[[v]|xs|nm xs]|];try solve[left;injection W as <-;lia].
destruct(bool_decide (v=n2w 0));cbn [negb andb] in W,Run;[left;injection W as <-;lia|].
destruct(clock st=?0) eqn:Z;[left;injection W as <-;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W;destruct(evaluate(walk_body,dec_clock st)) as [res u] eqn:B.
assert(nt:res<>Some TimeOut) by (intros ->;injection Run as <- _;contradiction).
destruct(source_work_total statement_steps walk_body (dec_clock st)) as [j J].
assert(M':mapped (dec_clock st)) by exact M.
assert(E':env_is (dec_clock st) (walking pos node nibs n)) by exact(placed_env s pos node nibs n E).
destruct(thin_facts F _ _ W0 pos node nibs n res j M' (world_exists F s) E' Le B nt J) as [Cap Next].
rewrite <-source_work_unfold,J in W.
destruct res as [res|].
{ left;destruct res;try(exfalso;exact(read_exit_control walk_reads walk_body eq_refl _ _ B));change(Some(4+(j+0))=Some k) in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl) as (D & pos' & node' & Eu & Le' & Pay).
cbn [repeats_loop] in W;destruct(source_work_total statement_steps loop u) as [a A];rewrite A in W;change(Some(4+(j+a))=Some k) in W;apply some_eq in W;subst k.
destruct(keeps_word_sound walk_pos walk_body eq_refl (dec_clock st) u) as [np NP];[|exact B|].
{ exists pos;unfold has_word,st,placed,assign_pair;cbn [dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos') as -> by (assert(Q:ValWord np=ValWord pos') by (refine(Eu walk_pos (ValWord pos') _ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B) as Less;cbn [clock dec_clock set_clock] in Less;change(clock st) with f in Less,Z.
assert(Stop:enters_loop walk_guard u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite Off in A;change(Some(4+0)=Some a) in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)walk_node) as[[[nn]|fs|nm fs]|] eqn:NN.
2-4:left;apply Stop,missing_node_guard;unfold has_word;intros x H;rewrite NN in H;discriminate H.
assert(nn=node') as -> by (assert(Q:ValWord nn=ValWord node') by (refine(Eu walk_node (ValWord node') _ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock (clock u) (placed s pos' node')).
{ unfold placed;rewrite <-lookup_frame_pair;apply walk_frame_rebuild;[exact(walk_frame (dec_clock st) u None (proj1 M') B)| |exact NP|exact NN].
intros x N0 P0;rewrite(walk_other x (dec_clock st) u N0 P0 B).
unfold st,placed,assign_pair;cbn [dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite <-U;exact Run|split;[rewrite <-U;exact A|]]]].
destruct Pay as [Pay|(-> & Pay & T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition walk_cell i:=mapped_cell (i/(L+1)).
Definition walk_place i:word 64:=n2w (i mod (L+1)).
Lemma place_small i:w2n (walk_place i)=i mod (L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(below_wrap n) as B;unfold wrap in B;pose proof(N.mod_lt i (L+1) ltac:(lia));change(dimword 64) with 18446744073709551616;lia. Qed.
Lemma placed_index (p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<mapped_cells*(L+1) /\walk_cell i=a /\walk_place i=p.
Proof.
intros D Le;destruct(mapped_index a D) as(c & Small & ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c) by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p) mod (L+1)=w2n p) by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize mapped_cells L Small Le;intros m l S B;nia.
Qed.

 
Definition frame_pairs:list (word 64*word 64):=List.map (fun i=>(walk_cell i,walk_place i)) (List.map N.of_nat (List.seq 0 (N.to_nat (mapped_cells*(L+1))))).
Lemma pairs_length:N.of_nat (List.length frame_pairs)=mapped_cells*(L+1).
Proof. unfold frame_pairs;rewrite !List.length_map,List.length_seq;apply N2Nat.id. Qed.
Lemma pair_in a p:ordinaryDomain a ->w2n p<=L ->List.In (a,p) frame_pairs.
Proof.
intros D Le;destruct(placed_index p a D Le) as (i & Small & <- & <-);unfold frame_pairs;apply List.in_map_iff;exists i;split;[reflexivity|].
apply List.in_map_iff;exists (N.to_nat i);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Definition stays (x:word 64*word 64):Prop:=w2n (snd x)<=L /\exists node',three_cells W0 (fst x) node' /\ordinaryDomain node'.
Lemma domain_large a:ordinaryDomain a ->2<w2n a.
Proof. intro D;pose proof(ordinary_cell a D) as [A _];refine(N.lt_le_trans _ _ _ _ A);vm_compute;reflexivity. Qed.
Lemma shift_injective (a b c:word 64):(a+c)%w=(b+c)%w ->a=b.
Proof. intro Eq0;pose proof(f_equal (fun x=>(x-c)%w) Eq0) as Q;cbv beta in Q;rewrite !WORD_ADD_SUB in Q;exact Q. Qed.
Lemma stays_count path:List.NoDup path ->(forall x,List.In x path ->stays x) ->3*N.of_nat (List.length path)<=mapped_cells*(L+1).
Proof.
intros U St;rewrite <-pairs_length.
apply(three_fold (fun x=>x) (fun x=>((fst x+n2w 40)%w,snd x)) (fun x=>((fst x+n2w 48)%w,snd x)));[exact U|..].
- intros x y _ _ Eq0;exact Eq0.
- intros [a p] [b q] _ _ Eq0;cbn [fst snd] in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn [fst snd] in Ea,Eb;apply shift_injective in Ea;congruence.
- intros [a p] [b q] _ _ Eq0;cbn [fst snd] in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn [fst snd] in Ea,Eb;apply shift_injective in Ea;congruence.
- intros x y X Y;destruct(St x X) as [_ (x' & (_ & _ & _ & X1 & X2 & X3) & Dx)],(St y Y) as [_ (y' & (_ & _ & _ & Y1 & Y2 & Y3) & Dy)].
pose proof(domain_large _ Dx) as Gx;pose proof(domain_large _ Dy) as Gy.
repeat split;intro Eq0;assert(Ea:=f_equal fst Eq0);cbn [fst] in Ea.
+ rewrite Ea,Y2 in X1;apply(f_equal (@w2n 64)) in X1;discriminate X1.
+ rewrite Ea,Y3 in X1;subst y';change(w2n (n2w 2:word 64)) with 2 in Gy;lia.
+ rewrite Ea,Y3 in X2;subst y';change(w2n (n2w 0:word 64)) with 0 in Gy;lia.
- intros [a p] X;destruct(St _ X) as [Lp (x' & (D1 & D2 & D3 & _) & _)];cbn [fst snd] in *;repeat split;apply pair_in;assumption.
Qed.
Definition loop_total:N:=2*(8+P)+1000*L+(still_cost+4)*(mapped_cells*(L+1)/3).
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f (placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work statement_steps loop (set_clock f (placed s pos node))=Some k ->k<=loop_total.
Proof.
intros Le Run Nt W.
destruct(marked_walk statement_steps loop (fun x:word 64*word 64=>placed s (snd x) (fst x)) (fun x=>w2n (snd x)<=L) stays
(2*(8+P)+1000*L) (still_cost+4) (fun x=>1000*w2n (snd x))) with (fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k) as (path & Un & St & Cost);[|exact Le|exact Run|exact Nt|exact W|].
- clear -M E;intros [nd ps] g o v h Fits Run Nt W;unfold Qc6q.at_frame in *;cbn [fst snd] in *.
destruct(loop_step ps nd g o v h Fits Run Nt W) as [B|(D0 & pos' & node' & g' & h' & Le' & Lt & Run' & W' & Pay)];[left;lia|].
destruct Pay as [Pay|(-> & Pay & T)].
+ right;exists (node',pos'),g',h';cbn [fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|left;lia]]]].
+ destruct(classic(ordinaryDomain node')) as [D'|Out].
* right;exists (node',ps),g',h';cbn [fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|right;split;[split;[exact Fits|exists node';split;assumption]|lia]]]]].
* left;destruct(loop_step ps node' g' o v h' Le' Run' Nt W') as [B|(D2 & _)];[unfold walk_round,still_cost in *;lia|].
exfalso;apply Out;exact D2.
- pose proof(stays_count path Un St) as Third;cbn [snd] in Cost;unfold loop_total.
assert(N.of_nat (List.length path)<=mapped_cells*(L+1)/3) by(apply N.div_le_lower_bound;lia).
assert((still_cost+4)*N.of_nat (List.length path)<=(still_cost+4)*(mapped_cells*(L+1)/3)) by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
 
Definition walk_total (L:N):N:=20+(2*(8+walk_round L)+1000*L+(still_cost+4)*(mapped_cells*(L+1)/3)).
Theorem trie_walk_work (s:state 64 F) nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->has_word s (strlit "nlen") n ->w2n n<=L ->
Qf4.work_at s (function_body guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change (function_body guestFn_trie_walk) with (Dec walk_pos One (panLang.Const(n2w 0))
(Seq (While walk_guard walk_body) (panLang.Return lookup_result))) in E,W.
set(total:=2*(8+walk_round (w2n n))+1000*w2n n+(still_cost+4)*(mapped_cells*(w2n n+1)/3)).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(still_cost+4)*(mapped_cells*(L+1)/3)).
{ unfold total;clear -Le;assert(R:walk_round (w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.div_le_mono;[discriminate|apply N.mul_le_mono_l,N.add_le_mono_r;exact Le]. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize (2*(8+walk_round L)+1000*L+(still_cost+4)*(mapped_cells*(L+1)/3));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps (panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps lookup_result))).
eapply fine_decl_at;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply fine_then_return;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var walk_pos (ValWord(n2w 0)) s) in *.
assert(Env:env_is st [(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn [set_var set_locals locals] in U;rewrite FLOOKUP_UPDATE in U;cbn [assoc] in A.
destruct(name_eqb_spec x (strlit "nibs")) as[->|_];[destruct(decide _) as[Q|_] in U;[discriminate Q|];congruence|].
destruct(name_eqb_spec x (strlit "nlen")) as[->|_];[destruct(decide _) as[Q|_] in U;[discriminate Q|];unfold has_word in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP (locals st) walk_node) as [[[node]|fs|nm fs]|] eqn:NN.
2-4:assert(off:enters_loop walk_guard st=false) by (apply missing_node_guard;unfold has_word;intros w Hw;rewrite NN in Hw;discriminate Hw);
rewrite source_work_unfold in J;cbn [work_layer] in J;rewrite off in J;change(Some(4+0)=Some j) in J;apply some_eq in J;subst j;unfold total;clear;generalize (walk_round (w2n n)) (1000*w2n n) ((still_cost+4)*(mapped_cells*(w2n n+1)/3));intros a b c;lia.
assert(Init:st=set_clock (clock st) (placed st (n2w 0) node)).
{ unfold placed;rewrite <-lookup_frame_pair;apply walk_frame_rebuild;[reflexivity|intros;reflexivity| |exact NN].
unfold has_word,st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env (n2w 0) node (clock st) res mid j ltac:(apply N.le_0_l) run nt J).
Qed.
 
Definition walk_spec:spec:=priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>walk_total (w2n n)|_=>0 end) (fun _ _=>True).
Lemma walk_decl:FLOOKUP guest_table (strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(function_body guestFn_trie_walk,Comb [One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F (strlit "trie_walk") walk_spec.
Proof.
apply priced_ok.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh [Hx Hr] r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as <- <- <-.
destruct vs as [|a [|b [|c [|? ?]]]];try discriminate Sh;cbn [List.map snd] in Sh.
destruct c as [[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s (entry_env [(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP (locals s) x=Some v) by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n (w2n n) M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold has_word;rewrite Ls;apply list_env;reflexivity.
Qed.
 
Definition nib_cost:N:=7000.
Definition nib_spec:spec:=fun vs w kx kr=>match vs with [_;panSem.Val (Word n);_]=>w2n n<=32 /\(forall k,k<=nib_cost ->kx k) /\forall v w' k,k<=nib_cost ->kr v w' k|_=>False end.
Definition splitting (b0:N) (a n c:word 64) (l:env) (_:world) (k:N):Prop:=exists i,
l=[(strlit "i",ValWord i);(strlit "key",ValWord a);(strlit "n",ValWord n);(strlit "out",ValWord c)] /\w2n i<=w2n n /\k<=b0+200*w2n i.
Lemma nib_ok:@spec_ok F (strlit "key_to_nibbles") nib_spec.
Proof.
assert(D:FLOOKUP guest_table (strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
apply(body_ok F [] 60 _ _ _ _ _ (specs_nil) D eq_refl);intros vs w kx kr Sh H.
destruct vs as [|a [|[[n]|?|? ?] [|c [|? ?]]]];try discriminate Sh;try contradiction;destruct a as [[a]|?|? ?];try discriminate Sh;destruct c as [[c]|?|? ?];try discriminate Sh;destruct H as (Le & Hx & Hr).
unfold guestFn_key_to_nibbles;open_step;walk;try solve[apply Hx;unfold after,nib_cost;lia].
apply(open_loop (splitting 60 a n c)).
{ exists (n2w 0);split;[reflexivity|];change(w2n (n2w 0:word 64)) with 0;unfold after;split;[apply N.le_0_l|lia]. }
intros l u k (i & -> & Li & Lk);reduce;walk;unfold after in *;tests;try solve[apply Hx;unfold nib_cost;lia].
all:try(apply(open_loop (splitting 80 a n c));[eexists;split;[reflexivity|split;[exact Li|unfold after;lia]]|]).
all:try match goal with |- goes _ _ _ _ _ _ _ _ _ _=>intros l' u' k' (i' & -> & Li' & Lk');reduce;walk;unfold after in *;tests;try solve[apply Hx;unfold nib_cost;lia|apply Hr;unfold nib_cost;lia] end.
all:try(intros l' u' k' (i' & -> & Li' & Lk');reduce;walk;unfold after in *;tests;try solve[apply Hx;unfold nib_cost;lia|apply Hr;unfold nib_cost;lia]).
all:pose proof(below_wrap n).
- assert(S4:w2n (i+n2w 4)%w=w2n i+4) by(apply add_small;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S4 in *;split;lia].
- assert(S1:w2n (i'+n2w 1)%w=w2n i'+1) by(apply add_small;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S1;split;lia].
Qed.
Definition lookup_table:specs:=[(strlit "key_to_nibbles",nib_spec);(strlit "trie_walk",walk_spec)].
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=Eval vm_compute in walk64+7100.
Theorem trie_lookup_work:@fine_budget F statement_steps (function_body guestFn_trie_lookup) trie_lookup_price.
Proof.
refine(goes_budget F lookup_table 30 _ [strlit "root";strlit "key_hash32"] _ _ _).
{ apply specs_cons;[exact nib_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,nib_spec,walk_spec;open_step;walk.
all:unfold after in *.
all:try match goal with H:_<=walk_total (w2n (n2w 64)) |- _=>rewrite (literal_value 64 ltac:(reflexivity)) in H;change(walk_total 64) with walk64 in H end.
all:unfold trie_lookup_price,walk64,nib_cost in *;first[lia|vm_compute;discriminate].
Qed.
End Walk.


Eval vm_compute in (walk_total 64,trie_lookup_price).
End QcIM.

Module QbOg.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.



Import Qa5h Qbn6 QbqU QbZX.
Import QcIL QbeS.

Import Qayo QaVb Qbue QbeS.
Import Qavq QbEX.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition count_new:N:=Eval vm_compute in Qc6o.count_steps QL2.domain_size.
Definition item_new:N:=Eval vm_compute in QbZ0.item_cost.
Definition fully_new:N:=Eval vm_compute in QbZ0.decode_cost.
Definition lookup_new:N:=Eval vm_compute in QcIM.trie_lookup_price.
Definition leaf_table:=fst fixed |+ (strlit "trie_lookup",lookup_new).
Definition leaf_new:N:=Eval vm_compute in match normal_quote (normal_lookup leaf_table) (function_body guestFn_ws_account_leaf) with Some n=>n|None=>0 end.
Lemma leaf_new_checked:normal_quote (normal_lookup leaf_table) (function_body guestFn_ws_account_leaf)=Some leaf_new.
Proof. vm_cast_no_check(eq_refl (Some leaf_new)). Qed.
Lemma leaf_table_ok F:@normal_env F (normal_lookup leaf_table).
Proof.
apply IRBackCapDecoderItems.set_price;[exact(proj1(fixed_good F))|intros ps p sh D].
assert(Q:FLOOKUP guest_table (strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb [One;One;One]))) by(vm_compute;reflexivity).
rewrite Q in D;injection D as _ <- _;exact(QcIM.trie_lookup_work F).
Qed.
Lemma leaf_new_price F:@fine_budget F statement_steps (function_body guestFn_ws_account_leaf) leaf_new.
Proof. exact(normal_quote_sound _ (leaf_table_ok F) _ _ leaf_new_checked). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Definition more_extras:=List.app extras decoder_rows.
Definition exit_given:=List.app more_extras [(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given (strlit "state_restore",0)].
 
Definition fast_fee_of:=match grow lean_rate (op_rows more_extras) op_loops 100%nat [] (function_body guestFn_ws_get_account_optional) with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:is_some (grow lean_rate (op_rows more_extras) op_loops 100%nat [] (function_body guestFn_ws_get_account_optional)) fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:rate_row:=(strlit "ws_get_account_optional",([top],fast_fee)).
Eval vm_compute in (leaf_new,fast_fee).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall (given_on root start) decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(given_one root start "ws_account_leaf" _ leaf_new _ (everywhere_reached _ _ _ _ (leaf_new_price F)));vm_compute;reflexivity.
- refine(given_one root start "trie_lookup" _ lookup_new _ (everywhere_reached _ _ _ _ (QcIM.trie_lookup_work F)));vm_compute;reflexivity.
- refine(given_one root start "rlp_list_count" _ count_new _ (everywhere_reached _ _ _ _ (QbZ0.count_price F)));vm_compute;reflexivity.
- refine(given_one root start "rlp_item" _ item_new _ (everywhere_reached _ _ _ _ (QbZ0.item_price F)));vm_compute;reflexivity.
- refine(given_one root start "rlp_decode_fully" _ fully_new _ (everywhere_reached _ _ _ _ (QbZ0.decode_price F)));vm_compute;reflexivity.
Qed.
Lemma more_given:List.Forall (given_on root start) extras ->List.Forall (given_on root start) more_extras.
Proof. intro G;unfold more_extras;apply List.Forall_app;split;[exact G|exact decoder_given]. Qed.


Hypothesis Given:List.Forall (given_on root start) more_extras.
Lemma ws_holds:rate_holds lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (op_rows_hold root start more_extras Given) (op_loops_hold root start) 100%nat _ [] _ s (is_some_eq _ _ fast_fee_ok) R M H (knows_none F s)).
Qed.
End Rows.
End QbOg.

Module QcIN.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.

Import Qbn6.
Import QbqU.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import Qa5h Qbn6 QbqU QbZX.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.

Import Qaie Qhx QrR Qq0 QagP.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QcIL QbeS.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition to_name:=strlit "decode_witness_to_mpt".
Definition node_name:=strlit "_decode_witness_node".
Definition to_body:=function_body guestFn_decode_witness_to_mpt.
Definition to_first:=match to_body with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition to_second:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition to_args1:=match to_body with DecCall _ _ _ a _=>a|_=>[] end.
Definition to_args2:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ a _))=>a|_=>[] end.
Definition to_args3:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ a _))))=>a|_=>[] end.
Definition keep_hash:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq (If _ p _) _)))))=>p|_=>panLang.Skip end.
Definition hash_guard:exp 64:=Cmp asm.NotEqual (Var Local (strlit "nd")) (panLang.Const (n2w 0)).
Definition after_node:=Seq (If hash_guard keep_hash panLang.Skip) (panLang.Return (Var Local (strlit "nd"))).
Definition node_bind:=DecCall (strlit "nd") One node_name to_args3 after_node.
Definition lookup_shape:=match to_body with DecCall _ _ _ _ (Seq _ (DecCall _ s _ _ _))=>s|_=>One end.
Lemma to_shape:to_body=DecCall (strlit "is_empty") One (strlit "memeq") to_args1 (Seq to_first (DecCall (strlit "r") lookup_shape (strlit "nodedb_lookup") to_args2 (Seq to_second node_bind))).
Proof. vm_compute;reflexivity. Qed.
Definition memeq_of:=match normal_lookup (fst fixed) (strlit "memeq") with Some n=>n|None=>0 end.
Definition memeq_fee:=Eval vm_compute in memeq_of.
Definition nodedb_of:=match normal_lookup (fst fixed) (strlit "nodedb_lookup") with Some n=>n|None=>0 end.
Definition nodedb_fee:=Eval vm_compute in nodedb_of.
Definition keep_of:=match flat_part (op_rows []) op_loops [] keep_hash with Some n=>n|None=>0 end.
Definition keep_fee:=Eval vm_compute in keep_of.
Lemma lows_checked:normal_lookup (fst fixed) (strlit "memeq")=Some memeq_fee /\normal_lookup (fst fixed) (strlit "nodedb_lookup")=Some nodedb_fee.
Proof. vm_cast_no_check(conj (eq_refl (Some memeq_fee)) (eq_refl (Some nodedb_fee))). Qed.
Lemma keep_checked:flat_part (op_rows []) op_loops [] keep_hash=Some keep_fee.
Proof. vm_cast_no_check(eq_refl (Some keep_fee)). Qed.


Definition small_quote p:=flat_part (op_rows []) op_loops [] p.
Lemma small_checked:(match small_quote to_first with Some n=>n<=?100|None=>false end)=true /\(match small_quote to_second with Some n=>n<=?100|None=>false end)=true.
Proof. vm_cast_no_check(conj (eq_refl true) (eq_refl true)). Qed.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+znode.
Print to_fee.


Lemma keep_calls:QaKm.avoids_exception evm_tag grow_calls keep_hash=true.
Proof. vm_compute;reflexivity. Qed.
Definition keep_rest:=match keep_hash with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma keep_shape:keep_hash=DecCall (strlit "h") One (strlit "alloc") [panLang.Const (n2w 32)] keep_rest.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_floor:Qv3.floor_ok keep_rest=true /\Qv3.floor_ok (DecCall (strlit "is_empty") One (strlit "memeq") to_args1 panLang.Skip)=true /\
Qv3.floor_ok (DecCall (strlit "r") lookup_shape (strlit "nodedb_lookup") to_args2 panLang.Skip)=true.
Proof. vm_compute;auto. Qed.
Lemma guard_shape:hash_guard=Cmp asm.NotEqual (Var Local (strlit "nd")) (panLang.Const (n2w 0)).
Proof. reflexivity. Qed.
Definition node_body:=function_body guestFn__decode_witness_node.
Lemma node_checks:Qv3.floor_ok node_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_decl:body_of (FLOOKUP guest_table node_name)=node_body.
Proof. vm_compute;reflexivity. Qed.
Lemma steps_fit:statement_steps to_body<=20 /\statement_steps (DecCall (strlit "r") lookup_shape (strlit "nodedb_lookup") to_args2 (Seq to_second node_bind))<=20 /\statement_steps node_bind<=20 /\statement_steps after_node<=20 /\
statement_steps (If hash_guard keep_hash panLang.Skip)<=20 /\statement_steps (panLang.Skip:prog 64)<=20 /\statement_steps (panLang.Return (Var Local (strlit "nd")):prog 64)<=20 /\statement_steps (Seq to_second node_bind)<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma sizes:keep_fee<=lean_rate /\decode_fee<=lean_rate*31 /\znode+200<=lean_rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque node_body evaluate guest_table source_work fixed op_rows op_loops flat_part walk known upper_map keep_hash to_first to_second to_args1 to_args2 to_args3 lookup_shape.
Section Row.
Context {F:Type} (root:prog 64) (start:state 64 F).
Implicit Types s t u z:state 64 F.
Lemma keep_takes s t r:mapped s ->has_heap s ->evaluate(keep_hash,s)=(r,t) ->alive r=true ->r=None \/(exists v,r=Some (panSem.Return v)) \/r=Some panSem.Break \/r=Some panSem.Continue ->room t+32<=room s /\has_heap t.
Proof.
intros M H E A Kind;pose proof(QbZL.alloc_bind_takes (F:=F) (strlit "h") One (n2w 32) keep_rest (proj1 keep_floor))as T.
rewrite <-keep_shape in T.
assert(S:settles r=true) by(destruct Kind as[->|[(v & ->)|[-> | ->]]];reflexivity).
destruct(T s t r M H E S)as(X & Y);change(w2n (n2w 32:word 64)+0)with 32 in X;exact(conj X Y).
Qed.
Lemma keep_rich s:reached root start keep_hash s ->mapped s ->has_heap s ->forall r t k,evaluate(keep_hash,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps keep_hash s=Some k ->alive r=true ->
k+lean_rate*room t+lean_rate*32<=keep_fee+lean_rate*room s /\has_heap t.
Proof.
intros Site M H r t k E Nt W A.
assert(Q:room t+32<=room s /\has_heap t).
{ refine(keep_takes s t r M H E A _).
destruct r as[[]|];try discriminate A;eauto.
cbn [alive] in A;destruct(name_eqb_spec m evm_tag)as[->|];[|discriminate A].
destruct(@QaKm.avoids_exception_sound evm_tag grow_calls (@grow_calls_free) F keep_hash keep_calls s t _ (proj1 M) E). }
destruct Q as(X & Y);split;[|exact Y].
pose proof(proj1(flat_paid (op_rows []) op_loops root start (op_rows_hold root start [] (List.Forall_nil _)) (op_loops_hold root start) [] keep_hash keep_fee s keep_checked Site M (knows_none F s)) r t k E Nt W)as B.
nia.
Qed.
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Lemma return_alive s e:has_heap s ->alive_at lean_rate s (panLang.Return e) (statement_steps (panLang.Return e:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[v|];[|injection E as <- <-;discriminate A].
destruct(_ <=? _) in E;injection E as <- <-;[|discriminate A];split;[change(room(empty_locals s))with(room s);lia|exact H].
Qed.
Lemma skip_alive s:has_heap s ->alive_at lean_rate s panLang.Skip (statement_steps (panLang.Skip:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <- <-;split;[lia|exact H].
Qed.
Lemma guard_value s w:FLOOKUP (locals s) (strlit "nd")=Some (ValWord w) ->eval s hash_guard=Some (ValWord (if bool_decide(w=n2w 0) then n2w 0 else n2w 1)).
Proof.
intro L;unfold hash_guard;cbn [eval];rewrite L;cbn;unfold asm.word_cmp;destruct(bool_decide(w=n2w 0)) eqn:Z;cbn;
(destruct(bool_decide _) eqn:Z2;first[reflexivity|exfalso;first[apply bool_decide_spec in Z|idtac];first[apply bool_decide_spec in Z2|idtac];first[congruence|
(pose proof(proj2 (bool_decide_spec _) Z) as X;congruence)|(pose proof(proj2 (bool_decide_spec _) Z2) as X;congruence)]]).
Qed.
Lemma after_zero s:has_heap s ->FLOOKUP (locals s) (strlit "nd")=Some (ValWord (n2w 0)) ->alive_at lean_rate s after_node 80.
Proof.
intros H L;pose proof steps_fit as(_ & _ & _ & _ & S1 & S2 & S3 & _).
refine(alive_more lean_rate s _ _ _ (alive_seq lean_rate s _ _ _ _ (alive_if lean_rate s _ _ _ (statement_steps (panLang.Skip:prog 64)) _) (fun u _ Hu=>return_alive u _ Hu)) _);[|lia].
intros w V;rewrite(guard_value s _ L),(proj2 (bool_decide_spec _) eq_refl) in V;injection V as <-;rewrite(proj2 (bool_decide_spec _) eq_refl);exact(skip_alive s H).
Qed.
Lemma seq_split s (p q:prog 64) r t k:evaluate(Seq p q,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (Seq p q) s=Some k ->exists o u j,evaluate(p,s)=(o,u) /\source_work statement_steps p s=Some j /\
(((exists o1,o=Some o1) /\r=o /\t=u /\k=1+j) \/(o=None /\exists i,evaluate(q,u)=(r,t) /\source_work statement_steps q u=Some i /\k=1+(j+i))).
Proof.
intros E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u] eqn:Ei;rewrite <-?source_work_unfold in W;destruct(source_work_total statement_steps p s)as[j Jq];rewrite Jq in W.
exists o,u,j;split;[reflexivity|split;[exact Jq|]];destruct o as[o|].
- left;injection E as <- <-;split;[eexists;reflexivity|split;[reflexivity|split;[reflexivity|injection W as X;exact (eq_sym X)]]].
- right;split;[reflexivity|];destruct(source_work_total statement_steps q u)as[i Iw];rewrite Iw in W;exists i;split;[exact E|split;[exact Iw|injection W as X;exact (eq_sym X)]].
Qed.
Lemma if_split s e c (p q:prog 64) r t k:eval s e=Some (ValWord c) ->c<>n2w 0 ->evaluate(If e p q,s)=(r,t) ->source_work statement_steps (If e p q) s=Some k ->
evaluate(p,s)=(r,t) /\exists h,source_work statement_steps p s=Some h /\k=statement_steps (If e p q)+h.
Proof.
intros V Nc E W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E,W.
rewrite <-?source_work_unfold in W;destruct(bool_decide(c=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|unfold ValWord in E,W;cbn beta iota in E,W;rewrite Z in E,W;cbn [negb] in E,W].
split;[exact E|];destruct(source_work_total statement_steps p s)as[h Hw];rewrite Hw in W;exists h;split;[exact Hw|injection W as X;exact (eq_sym X)].
Qed.
 
Lemma after_rich s w:reached root start after_node s ->mapped s ->has_heap s ->FLOOKUP (locals s) (strlit "nd")=Some (ValWord w) ->w<>n2w 0 ->forall r t k,evaluate(after_node,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps after_node s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+60+lean_rate*room s /\has_heap t.
Proof.
intros Site M H L Nz r t k E Nt W A;pose proof steps_fit as(_ & _ & _ & _ & S1 & S2 & S3 & _).
assert(Z:bool_decide(w=n2w 0)=false) by(destruct(bool_decide(w=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(Vc:exists c,eval s hash_guard=Some (ValWord c) /\c<>n2w 0).
{ eexists;split;[rewrite(guard_value s w L),Z;reflexivity|intro X;apply(f_equal w2n) in X;vm_compute in X;discriminate X]. }
destruct Vc as(c & V & Nc).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Site (seq_left_run _ _ s)) (branch_run _ _ _ s _ V))as Kr;destruct(bool_decide(c=n2w 0)) eqn:Z1 in Kr;[apply bool_decide_spec in Z1;contradiction|cbn [negb] in Kr].
destruct(seq_split s _ _ r t k E Nt W)as(o & u & j & Ei & Jq & Rest).
destruct(if_split s _ c _ _ o u j V Nc Ei Jq)as(Ek & h & Hw & Qj).
destruct Rest as[(_ & -> & -> & Qk)|(-> & i & Eq & Iw & Qk)].
- destruct(keep_rich s Kr M H o u h Ek Nt Hw A)as(X & Y);split;[lia|exact Y].
- destruct(keep_rich s Kr M H None u h Ek ltac:(discriminate) Hw eq_refl)as(X & Y).
destruct(return_alive u _ Y r t i Eq Nt Iw A)as(X1 & Y1);split;[lia|exact Y1].
Qed.
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->alive_at lean_rate s node_bind (znode+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_ & _ & S1 & _);pose proof sizes as(K1 & K2 & K3).
unfold node_bind in E,W,S1,Site;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;discriminate A].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;discriminate A].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s node_name to_args3 body ls rt) by (exists vs;auto).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ Bd M).
pose proof L as L0;rewrite(proj1 M) in L0;unfold lookup_code in L0.
destruct(FLOOKUP guest_table node_name)as[[ps [b sh]]|] eqn:D;[|discriminate L0];destruct(andb _ _) eqn:Cc in L0;[|discriminate L0];injection L0 as Eb El Er.
apply andb_true_iff in Cc as [_ Shs];apply bool_decide_spec in Shs.
assert(Nb:body=node_body) by(rewrite <-Eb;transitivity(body_of (FLOOKUP guest_table node_name));[rewrite D;reflexivity|exact node_decl]).
assert(Dear:alive_at lean_rate (set_locals ls (dec_clock s)) body decode_fee).
{ pose proof(rate_alive _ _ _ _ (decode_holds root start Hot))as Ra;unfold decode_row in Ra;cbn [fst snd] in Ra.
subst b;refine(alive_paid _ _ _ _ (Qawz.hot_rate_lift root start body decode_fee _ _ (set_locals ls (dec_clock s)) _ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some (panSem.Return v) ->zeroish v ->j<=znode).
{ intros v -> Zv;subst b.
refine(proj2 (node_zero ps body sh D vs (set_locals ls (dec_clock s)) _ z j M (eq_sym El) _ Bd Good J) znode v eq_refl eq_refl Zv).
clear -Shs;induction Shs;constructor;assumption. }
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection E as <- <-;discriminate A].
- destruct (andb _ _) eqn:Sh;[|injection E as <- <-;discriminate A].
apply Bool.andb_true_iff in Sh as [Q1 Q2];apply bool_decide_spec in Q1;apply bool_decide_spec in Q2.
destruct(Dear _ _ _ Bd Good J eq_refl)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert(Rz:room z<=room s).
{ refine(proj1 (Qv3.floor_room body (set_locals ls (dec_clock s)) z _ _ M H Bd eq_refl));rewrite Nb;exact(node_checks). }
lazymatch type of W with context [source_work _ after_node ?entry] =>set(en:=entry) in * end.
destruct (source_work_total statement_steps after_node en) as [h Hw];rewrite Hw in W.
destruct (evaluate(after_node,en)) as [o2 y] eqn:Qe;injection E as <- <-.
assert(Rn:reached root start after_node en) by(refine(reached_child _ _ _ _ _ _ Site _);eapply continuation_run;eassumption).
assert(Qk:statement_steps (DecCall (strlit "nd") One node_name to_args3 after_node)+(j+h)=k) by(injection W as X0;exact X0).
destruct v as[[w]| |];try discriminate Q1.
assert(Ln:FLOOKUP (locals en) (strlit "nd")=Some (ValWord w)) by(exact(set_same (set_locals (locals s) z) (strlit "nd") (ValWord w))).
change(room en)with(room z) in *.
lazymatch goal with |-_+_*room ?w<=_ /\_=>change(room w)with(room y) end.
destruct(classic(w=n2w 0))as[->|Nz].
+ pose proof(Cheap _ eq_refl (or_introl eq_refl))as Cj;destruct(after_zero en Y Ln o2 y h Qe Nt Hw A)as(X2 & Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 Cj X2 Rz;nia|exact Y2].
+ destruct(after_rich en w Rn Mz Y Ln Nz o2 y h Qe Nt Hw A)as(X2 & Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 X X2 K1 K2;nia|exact Y2].
- exfalso;injection E as <- <-;cbn [alive] in A;destruct(name_eqb_spec eid evm_tag)as[->|];[|discriminate A].
subst b;exact(Qc6p.called_quiet _ _ _ _ _ z exn Qc6p.node_listed D (M:mapped (set_locals ls (dec_clock s))) Bd).
Qed.
Lemma small_alive s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->alive_at lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|] eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(flat_paid (op_rows []) op_loops root start (op_rows_hold root start [] (List.Forall_nil _)) (op_loops_hold root start) [] p n s Sq Re M (knows_none F s))as(B & Fl).
exact(alive_more lean_rate s p _ _ (alive_flat lean_rate s p n Fl M H B) Q).
Qed.
Lemma low_call s f args body ls rt n:normal_lookup (fst fixed) f=Some n ->mapped s ->QJ.entry_call s f args body ls rt ->Qf4.work_at (set_locals ls (dec_clock s)) body n.
Proof.
intros Q M (vs & _ & L & _) r t k E Nt W;rewrite(proj1 M) in L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f)as[[ps [b sh]]|] eqn:D;[|discriminate L];destruct(andb _ _);[|discriminate L];injection L as <- <- <-.
exact(proj1(fixed_good F) f _ _ _ _ D Q (set_locals _ (dec_clock s)) r t k M E Nt W).
Qed.
Theorem decode_alive:alive_row lean_rate root start (to_name,([top;top],to_fee)).
Proof.
intros ps body sh D s vs Site M H _ _ _;cbn [fst snd] in *.
assert(Eb:body=to_body) by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity);subst body.
pose proof steps_fit as(S0 & S1 & _ & _ & _ & _ & _ & S2);rewrite to_shape in Site,S0 |-*.
refine(alive_more lean_rate s _ _ _ (alive_bind_flat lean_rate 0 s _ _ _ _ _ memeq_fee (1+(100+(20+(nodedb_fee+(1+(100+(znode+100)))-lean_rate*0)))) M H (fun body ls rt En=>low_call s _ _ body ls rt _ (proj1 lows_checked) M En) (proj1 (proj2 keep_floor)) _ _) _).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(alive_seq lean_rate en _ _ _ _ (small_alive en to_first (proj1 small_checked) (reached_child _ _ _ _ _ _ Ren (seq_left_run _ _ en)) Me He) _).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren (seq_right_run _ _ en u Eu))as Ru;pose proof(mapped_preserved _ _ _ _ Eu Me)as Mu.
refine(alive_more lean_rate u _ _ _ (alive_bind_flat lean_rate 0 u _ _ _ _ _ nodedb_fee (1+(100+(znode+100))) Mu Hu (fun body ls rt En=>low_call u _ _ body ls rt _ (proj2 lows_checked) Mu En) (proj2 (proj2 keep_floor)) _ _) _).
+ intros;lia.
+ intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(alive_seq lean_rate e2 _ _ _ _ (small_alive e2 to_second (proj2 small_checked) (reached_child _ _ _ _ _ _ R2 (seq_left_run _ _ e2)) M2 H2) _).
intros u2 E2 Hu2;exact(node_alive u2 (reached_child _ _ _ _ _ _ R2 (seq_right_run _ _ e2 u2 E2)) (mapped_preserved _ _ _ _ E2 M2) Hu2).
+ clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+znode<=to_fee) by(vm_compute;discriminate);lia.
Qed.
End Row.
End QcIN.

Module QbJu.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.



Import Qa5h Qbn6 QbqU QbZX.
Import QcIL QbeS.

Import Qayo QaVb Qbue QbeS.

Import Qavq QbEX.
Import QbOg.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition later_names:=List.filter (fun a=>negb (name_eqb (fst a) (strlit "decode_witness_to_mpt"))) late_names.
Definition to_row:rate_row:=(QcIN.to_name,([top;top],QcIN.to_fee)).
Definition few_paid T X:=fold_rates lean_rate T X 200 late_names (ws_row::fold_rates lean_rate T X 200 tab_names [with_pre few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) more_extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre few_pre).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Lemma few_paid_hold:List.Forall (rate_holds lean_rate root start) (few_paid (op_rows more_extras) op_loops).
Proof.
unfold few_paid;apply fold_rates_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply fold_rates_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names (to_row::ws_row::fold_alive lean_rate T X P 200 tab_names ((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 rate_plan (low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 create_plan (low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 exit_plan (low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200 [(strlit "op",a)] dispatcher.
Definition low_mid_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of (low_arm T X P (low_mid T X P)) paid_ranges.
Definition low_mid_flat_of:=match low_mid_most with Some n=>n|None=>0 end.
Definition low_mid_flat:=Eval vm_compute in low_mid_flat_of.
Print low_mid_flat.
Lemma low_mid_checked:is_some low_mid_most low_mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_high_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of (low_arm T X P (low_high T X P)) split_all.
Definition low_high_flat_of:=match low_high_most with Some n=>n|None=>0 end.
Definition low_high_flat:=Eval vm_compute in low_high_flat_of.
Print low_high_flat.
Lemma low_high_checked:is_some low_high_most low_high_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_select R:=lwalk lean_rate (op_rows more_extras) op_loops [] R 200 [] frame_step_select.
Definition low_select_flat_of:=match low_select [(dispatch_name,([top],low_high_flat))] with Some n=>n|None=>0 end.
Definition low_select_flat:=Eval vm_compute in low_select_flat_of.
Print low_select_flat.
Lemma low_select_checked:is_some (low_select [(dispatch_name,([top],low_high_flat))]) low_select_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=few_paid (op_rows more_extras) X in lwalk lean_rate T X P (low_exit T X P) 200 [] frame_finish_select.
Definition low_exit_flat_of:=match low_exit_quote with Some n=>n|None=>0 end.
Definition low_exit_flat:=Eval vm_compute in low_exit_flat_of.
Print low_exit_flat.



Local Opaque evaluate guest_table guestAst source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk fold_live op_rows op_loops fold_rates fold_alive grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) more_extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre few_pre).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Lemma low_base_hold P:List.Forall (given_on root start) P ->List.Forall (alive_row lean_rate root start) (low_base (op_rows P) op_loops (few_paid (op_rows more_extras) op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof (few_paid_hold root start Given Pre Hot) as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(QcIN.decode_alive root start Hot)|constructor;[exact(rate_alive _ _ _ _ (ws_holds root start Given))|]]].
apply fold_alive_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _ (rate_alive _ _ _) Q).
Qed.
Lemma low_mid_hold:List.Forall (alive_row lean_rate root start) (low_mid (op_rows more_extras) op_loops (few_paid (op_rows more_extras) op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact (few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall (alive_row lean_rate root start) (low_high (op_rows more_extras) op_loops (few_paid (op_rows more_extras) op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact (few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
Lemma low_dispatch_alive:alive_row lean_rate root start (dispatch_name,([top],low_high_flat)).
Proof.
intros ps body sh D s vs Site M H _ _ _.
cbn [fst] in D;rewrite dispatch_decl in D;injection D as _ <- _.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid _ _ _ a (is_some_eq _ _ low_high_checked) Ia)as(j & Q & Le).
exact(alive_more _ _ _ _ _ (lwalk_ok _ _ _ _ _ root start (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) low_high_hold 200%nat _ _ _ s Q Site M H Kn) Le).
Qed.
Lemma low_select_alive s:reached root start frame_step_select s ->mapped s ->has_heap s ->alive_at lean_rate s frame_step_select low_select_flat.
Proof.
intros Site M H;assert(D:List.Forall (alive_row lean_rate root start) [(dispatch_name,([top],low_high_flat))]) by(constructor;[exact low_dispatch_alive|constructor]).
refine(lwalk_ok _ _ _ [] _ root start (op_rows_hold root start more_extras Given) (op_loops_hold root start) (List.Forall_nil _) D 200%nat _ _ _ s (is_some_eq _ _ low_select_checked) Site M H (knows_none F s)).
Qed.


End Alive.
End QbJu.

Module QbBb.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import Qbue QbJu.
Import Qavq QbEX.
Import QbOg.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk op_rows op_loops fold_rates fold_alive fold_live grow.
 
Definition low_quick_price:=Eval vm_compute in 139+low_mid_flat.
Definition low_cleanup_price:=Eval vm_compute in 31+low_exit_flat.
Definition low_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+low_exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) more_extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre few_pre).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Let skip:=[84;85;240;245].
Lemma low_ranges:List.forallb (fun v=>orb (listed skip v) (List.existsb (fun a=>insideb a v) paid_ranges)) all_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive (s:state 64 F) a:List.In a paid_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s [(strlit "op",a)] ->alive_at lean_rate s dispatcher low_mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(most_paid _ _ _ a (is_some_eq _ _ low_mid_checked) Ia)as(j & Q & Le).
exact(alive_more _ _ _ _ _ (lwalk_ok _ _ _ _ _ root start (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (low_mid_hold root start Given Pre Hot) 200%nat _ _ _ s Q Site M H Kn) Le).
Qed.
Theorem low_opcodes s t k:reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
has_heap t /\room t<=room s /\
(k+lean_rate*room t<=low_quick_price+lean_rate*room s \/(exists b j,List.In (w2n b) skip /\~cleanup_step s t k /\open_round s t b j /\k<=139+j) \/cleanup_step s t k).
Proof.
intros At M Heap Run W.
destruct(floor_room _ s t None floor_round M Heap Run eq_refl) as [Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof low_ranges as All.
destruct(classic(cleanup_step s t k)) as [Clean|NC];[right;right;exact Clean|].
destruct(frame_iteration_split s t k (proj1 M) Run W) as [Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=frame_call_state (before_selection s) pc) in *;set(entry:=dispatch_entry at_call (w2w b)) in *.
destruct(frame_call_execution at_call u _ j' (proj1 M) Byte Go J') as (z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as [(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room (state_frame t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ E (M:mapped entry)).
pose proof(guest_quote_sound statement_steps 3 _ _ frame_handler_quote (set_var (strlit "err") exn (set_locals (locals at_call) z)) h (proj1 Mz) H) as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room (state_frame t)<=room z);rewrite Same;exact(proj1(floor_room _ (set_var (strlit "err") exn (set_locals (locals at_call) z)) u None floor_error Mz Hz Handler eq_refl)). }
destruct Cost as (Cost & r & E & Nt & Rs & Low).
destruct(listed skip (w2n b)) eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as (v & In & Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _) All (w2n b) (byte_listed b)) as Rg;cbv beta in Rg;rewrite Open in Rg;cbn [orb] in Rg.
apply List.existsb_exists in Rg as (a & Ia & Ha).
pose proof(reached_iteration_dispatch root start s t k pc (proj1 M) At Run W NC Pc) as Call.
pose proof(reached_dispatch_entry root start at_call u _ (proj1 M) Call Byte Go) as There.
assert(Kn:knows entry [(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn [rassoc] in Ry;destruct(name_eqb_spec y (strlit "op")) as [->|];[|discriminate Ry];injection Ry as <-.
unfold entry,dispatch_entry in Ly;cbn [set_locals locals] in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(insideb_sound a _ Ha). }
destruct(mid_alive entry a Ia There (M:mapped entry) (Heap:has_heap entry) Kn r z j E Nt J Rs) as [Paid Hz].
specialize(Low Hz);change(room entry) with(room s) in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change low_quick_price with(139+low_mid_flat);lia.
Qed.
End Round.
End QbBb.

Module QbZ1.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt.

Import QaOz QaMV.
Import Qal0.
Import Qbue QbJu.
Import QbBb.
Import Qavq QbEX.
Import QbOg.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work walk awalk lwalk upper_map low_opcodes.
 
Lemma extras_from {F} (s:state 64 F):List.Forall (given_on frame_iteration s) round_given ->
reached_budget frame_iteration s (function_body guestFn_destroy_storage) marked_price ->List.Forall (given_on frame_iteration s) extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall (given_on frame_iteration s) round_given ->
reached_budget frame_iteration s (function_body guestFn_destroy_storage) marked_price ->List.Forall (given_on frame_iteration s) more_extras.
Proof. intros G Site;exact(more_given _ _ (extras_from s G Site)). Qed.
Lemma hot_inside {F} root (start s:state 64 F):reached root start frame_iteration s ->paid_env witness_rate root start (QKP.rate_of hot_layers) ->
paid_env witness_rate frame_iteration s (QKP.rate_of hot_layers).
Proof. intros At E f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price.
Hypothesis Given:given_in_rounds round_given.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) lean_rate low_quick_price).
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given done_pairs_hold) (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & _) & E & _) s t j At M Heap Run W.
pose proof(more_from s (G s At) (Site s At))as Gm.
exact(proj2(low_opcodes frame_iteration s Gm (pre_entry _ _ _ (few_precompile_paid _ _ (G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) s t j (reached_root _ _) M Heap Run W)).
Qed.


Lemma select_edge {F} (s:state 64 F):reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s).
Proof. refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). Qed.




End Premises.
Print low_quick_price.
Print low_cleanup_price.
Print low_done_exit.
End QbZ1.

Module QdLj.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QaGy.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt.

Import QaOz QaMV.
Import Qal0.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work walk awalk upper_map op_opcodes.
 
Lemma extras_from {F} (s:state 64 F):List.Forall (given_on frame_iteration s) round_given ->
reached_budget frame_iteration s (function_body guestFn_destroy_storage) marked_price ->List.Forall (given_on frame_iteration s) extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOd.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma hot_inside {F} root (start s:state 64 F):reached root start frame_iteration s ->paid_env witness_rate root start (QKP.rate_of hot_layers) ->
paid_env witness_rate frame_iteration s (QKP.rate_of hot_layers).
Proof. intros At E f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price.
Hypothesis Given:given_in_rounds round_given.




Lemma select_edge {F} (s:state 64 F):reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s).
Proof. refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). Qed.




End Premises.
Print op_quick_price.
Print op_cleanup_price.
Print op_done_exit.
End QdLj.

Module QdLk.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt QdLj.
Import Qbue QbJu.
Import Qavq QbEX.
Import QbOg.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition byte_quote:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=low_high T X P in
List.map (fun n=>match low_arm T X P R (N.of_nat n,N.of_nat n) with Some x=>x|None=>0 end) (List.seq 0 256).
Definition byte_prices:=Eval vm_compute in byte_quote.
Definition byte_price v:N:=List.nth (N.to_nat v) byte_prices 0.
Lemma bytes_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=low_high T X P in
List.forallb (fun v=>is_some (low_arm T X P R (v,v)) (byte_price v)) all_bytes)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Print byte_prices.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk op_rows op_loops fold_rates fold_alive fold_live grow byte_prices.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) more_extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre few_pre).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Lemma byte_arm v:List.In v all_bytes ->low_arm (op_rows more_extras) op_loops (few_paid (op_rows more_extras) op_loops) (low_high (op_rows more_extras) op_loops (few_paid (op_rows more_extras) op_loops)) (v,v)=Some (byte_price v).
Proof. intro I;pose proof bytes_checked as Q;cbv zeta in Q;exact(is_some_eq _ _ (proj1(List.forallb_forall _ _) Q v I)). Qed.
Lemma byte_alive (s:state 64 F) v:List.In v all_bytes ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s [(strlit "op",(v,v))] ->alive_at lean_rate s dispatcher (byte_price v).
Proof.
intros Ia Site M H Kn.
exact(lwalk_ok _ _ _ _ _ root start (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (low_high_hold root start Given Pre Hot) 200%nat _ _ _ s (byte_arm v Ia) Site M H Kn).
Qed.
Theorem op_byte_round s t k:reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/exists b j,open_round s t b j /\k<=139+j /\k+lean_rate*room t<=139+byte_price (w2n b)+lean_rate*room s.
Proof.
intros At M Heap Run W.
destruct(classic(cleanup_step s t k)) as [Clean|NC];[left;exact Clean|].
destruct(frame_iteration_split s t k (proj1 M) Run W) as [Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=frame_call_state (before_selection s) pc) in *;set(entry:=dispatch_entry at_call (w2w b)) in *.
destruct(frame_call_execution at_call u _ j' (proj1 M) Byte Go J') as (z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as [(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room (state_frame t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ E (M:mapped entry)).
pose proof(guest_quote_sound statement_steps 3 _ _ frame_handler_quote (set_var (strlit "err") exn (set_locals (locals at_call) z)) h (proj1 Mz) H) as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room (state_frame t)<=room z);rewrite Same;exact(proj1(floor_room _ (set_var (strlit "err") exn (set_locals (locals at_call) z)) u None floor_error Mz Hz Handler eq_refl)). }
destruct Cost as (Cost & r & E & Nt & Rs & Low).
right;exists b,j;split;[exists pc;auto|split;[exact Cost|]].
pose proof(byte_listed b) as Ia.
assert(Ha:insideb (w2n b,w2n b) (w2n b)=true) by(unfold insideb;cbn [fst snd];rewrite N.leb_refl;reflexivity).
set(a:=(w2n b,w2n b)) in *.
pose proof(reached_iteration_dispatch root start s t k pc (proj1 M) At Run W NC Pc) as Call.
pose proof(reached_dispatch_entry root start at_call u _ (proj1 M) Call Byte Go) as There.
assert(Kn:knows entry [(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn [rassoc] in Ry;destruct(name_eqb_spec y (strlit "op")) as [->|];[|discriminate Ry];injection Ry as <-.
unfold entry,dispatch_entry in Ly;cbn [set_locals locals] in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(insideb_sound a _ Ha). }
destruct(byte_alive entry (w2n b) Ia There (M:mapped entry) (Heap:has_heap entry) Kn r z j E Nt J Rs) as [Paid Hz].
specialize(Low Hz);change(room entry) with(room s) in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);lia.
Qed.
End Round.
End QdLk.

Module Qb7e.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QaGy.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt.

Import QaOz QaMV.
Import Qal0.
Import Qbue Qc6k.
Import QdK6.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work walk awalk lwalk upper_map low_opcodes.
 

Import QbEX QbZY QbOg QbJu QbBb QbZ1 QdLk QbJs.
Definition excluded_read:list N:=[84;85;240;245;241;242;244;250;255;49;63;59;60].
Definition read_fee:=Eval vm_compute in List.fold_right N.max 0 (List.map(fun i=>if List.existsb(N.eqb i) excluded_read then 0 else 139+byte_price i) all_bytes).
Print read_fee.
Lemma read_check:List.forallb (fun i=>List.existsb (N.eqb i) excluded_read || (139+byte_price i<=?read_fee)) all_bytes=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma read_cases (b:word 8):List.In (w2n b) excluded_read \/ 139+byte_price (w2n b)<=read_fee.
Proof.
pose proof read_check as Check;rewrite List.forallb_forall in Check.
specialize(Check _ (byte_listed b));apply Bool.orb_true_iff in Check as[C|C].
- apply List.existsb_exists in C as[i [I E]];apply N.eqb_eq in E;left;now rewrite E.
- right;now apply N.leb_le.
Qed.
Section Premises.

Hypothesis Sm:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price.
Hypothesis Given:given_in_rounds round_given.
Theorem read_price:covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) lean_rate read_fee).
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given QbgO.done_pairs_hold) (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & _) & E & _) s t j At M Heap Run W.
pose proof(more_from s (G s At) (Site s At))as Gm.
split;[exact(proj1(proj2(low_opcodes frame_iteration s Gm (pre_entry _ _ _ (few_precompile_paid _ _ (G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) s t j (reached_root _ _) M Heap Run W)))|].
destruct(op_byte_round frame_iteration s Gm (pre_entry _ _ _ (few_precompile_paid _ _ (G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) s t j (reached_root _ _) M Heap Run W)as[Clean|(b & z & Op & L & Fee)].
- right;right;exact Clean.
- destruct(read_cases b)as[I|B].
+ right;destruct(classic(cleanup_step s t j));[right;assumption|left;exists b,z;auto].
+ left;lia.
Qed.
End Premises.
End Qb7e.

Module Qcr7.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import panSem panProps.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.

Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import QbeT QaMV QaOz.
Import Qbxs Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Import Qbbq.
Import Qaub.
Import Qbn7.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qbbp Qb7a Qbbq QbeT Qb7b QaRj QbZZ Qb7c Qbxs.
Import QaVa Qbxt.

Import Qbn7 Qb7d QbeT Qbxt.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qcgy.

Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Section Tags.
Definition no_calls (f:funname):bool:=false.
Definition trap_calls (f:funname):bool:=name_eqb f (strlit "trap_with").
Definition grow_calls (f:funname):bool:=name_eqb f (strlit "alloc")||name_eqb f (strlit "memcpy").
Lemma body_at f (vs:list(panSem.v 64)) b ls sh p:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table f)=Some p ->lookup_code guest_table f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP guest_table f)as[[ps[q rt]]|];[|discriminate D];injection D as <-;destruct(andb _ _)in L;[injection L as <- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "trap_with"))=Some(function_body guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "alloc"))=Some(function_body guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "memcpy"))=Some(function_body guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaKm.excludes_tag evm_tag F (function_body guestFn_trap_with).
Proof. refine(@QaKm.avoids_exception_sound evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f (vs:list(panSem.v 64)) b ls rt,trap_calls f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@QaKm.excludes_tag evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(name_eqb_spec f (strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f (vs:list(panSem.v 64)) b ls rt,grow_calls f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@QaKm.excludes_tag evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as [A|A].
- destruct(name_eqb_spec f (strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaKm.avoids_exception_sound evm_tag trap_calls (@trap_calls_free) F _ _);vm_compute;reflexivity.
- destruct(name_eqb_spec f (strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaKm.avoids_exception_sound evm_tag trap_calls (@trap_calls_free) F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaKm.excludes_tag evm_tag F (function_body guestFn_htab_grow).
Proof. refine(@QaKm.avoids_exception_sound evm_tag grow_calls (@grow_calls_free) F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes (c:word 64):32<=w2n(word_mul (word_add (word_mul c (n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2) mod 18446744073709551616=2*q /\r=q) by
(exists(((a*2) mod 18446744073709551616)/2),(((a*2) mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q & _ & -> & _);lia.
Qed.
Lemma alloc_entry:FLOOKUP guest_table (strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP (locals s) (strlit "ncap")=Some(ValWord(word_mul c (n2w 2))).
Definition eats (I:state 64 F ->Prop) p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s /\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I (Dec key sh e q) d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as <- <-;discriminate S].
destruct(bool_decide _);[|injection E as <- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as <- <-;exact(Q (set_var key v s) z o (K s v Is Ev) M H B S).
Qed.
Definition still (p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as <-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as <-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->Qv3.floor_ok p=true ->eats even q b ->eats even (Seq p q) b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L.
- injection E as <- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);
pose proof(straight_none p s u _ St L S)as X;discriminate X.
- destruct(floor_room p s u None Fl M H L eq_refl)as(X & Y).
assert(Iu:even u)by(destruct Is as(c & C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(mapped_preserved _ _ _ _ L M)Y E S)as(X2 & Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->
eats even q b ->eats even (DecCall key sh (strlit "alloc") [e] q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body [ls rt]]|]eqn:L;[|injection E as <- <-;discriminate S].
cbn [extra.OPT_MMAP] in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as <-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh as [|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as <- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as <- <-;discriminate S).
destruct(andb _ _);[|injection E as <- <-;discriminate S].
rewrite <-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(alloc_drop en z w _ (M:mapped en) H ltac:(unfold has_word;cbn;reflexivity) B)as(X & Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as <- <-;
assert(Ie:even en)by(destruct Is as(c & C);exists c;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);
destruct(Q en y o Ie(mapped_preserved _ _ _ _ B (M:mapped (set_locals _ (dec_clock s))))Y Qe S)as(X2 & Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with |-room ?w0+_<=_=>change(room w0)with(room y) end;lia|exact Y2].
Qed.
Lemma eats_floor I p:Qv3.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(floor_room p s t r Ok M H E(settles_resumes r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats (fun _=>True) (function_body guestFn_htab_grow) 32.
Proof.
refine(eats_dec _ (fun _=>True) _ _ _ _ _ _ (fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP (locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as <-;exists c;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v (c & C) _;exists c;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w (c & C) Ev;cbn [eval] in Ev.
replace w with(word_mul (word_add (word_mul c (n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as <-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match normal_lookup sharp_low (strlit "htab_grow") with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@fine_budget F statement_steps (function_body guestFn_htab_grow) grow_flat.
Proof. refine(env_price sharp_low "htab_grow" _ _ low_env _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root (start:state 64 F):alive_row lean_rate root start (strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=function_body guestFn_htab_grow)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn [alive] in A;destruct(name_eqb_spec m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _ (proj1 M) E). }
destruct(grow_eats s t r I M H E S)as(X & Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn [fst snd];nia.
Qed.
End Even.
End Qcr7.

Module QbEY.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qdb QaI Q4f Qft QKt QYl QadK QzS.
Import QxA QdR.
Import QzM.
Import Qa4u QHO.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qg1 QAb QsD Qo6 Qqb QmN.
Import Qqo Qbbj QeS QcW Qip Quc QgQ QiN QbM QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QaVZ QCc Qak0 QZK QEE Qagn QbX QeD Qqp QadR Qai Qa41 Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z QaV Qa9 QdL.
Import QbZA QbTG QbZB Qbxl.
Import QG Qdq Qbw QaJ Qb9 Qeb Qac QaD QZ.
Import QcF Qe7 Qfp Qgf QhE Qt1 QcO.
Import QcS Qe9 Qcr QaC QmU QmE QcE QeN.
Import Qbx QaA QeZ Qp4 Qi2.
Import QjZ Qej QbH Qqk.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Import QdP Qe4.
Import Qba Qao QOL QEj Qbp Qaf QcP QqB Qcv Qbn Qfx.
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import QsG Q1Q.
Import Qg6 QI7 QgW Qcf.
Import Qar Qbe Qup.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 Qj3 QIE Qs3 Qd1.
Import Qgo.
Import QDC.
Import Qhj Qkq Qa2 QbT.
Import QhW QO5.
Import QaH QjJ Qja Q2f QbE.
Import Qa1C Qazt.
Import QaRA Qeg Qbi QeO.
Import Qbk Qmc.
Import Qdh Qam.
Import Qb8 Qa3 Qh4 QaNU QabF Qbae Quo Qf7 Qc6 Qvg Qny QZy.
Import Qcu Qacs QJE QbK.
Import QhG QK4 QLQ Qa5M QasJ QEP Q2l Qct.
Import Q1c.
Import QFH Q9Q Qfu Qoq.
Import Qcro Q4N.
Import Qa4k Qbt QcR QbC Qyn Qag Qa4 Qp8 Qjw Qm1 Qbde Qcm ProtectedGlobal.
Import QQj Qbf Qpw QmR Qdv.

Import QaDi.
Import QuS QFA QM1 QrL.
Import QkS QaKg QaFh Q5H.
Import Qab QhH Qa0a.
Import QcY.
Import QlX.
Import QJy QKa Qyi Qcs.
Import Qaq QaK Qnu Qad Qi3 Qb6L QbA1 QbqJ QtK Qc0 QaM6 QH6 QaG.
Import QaJD Qcrp.
Import Qa1 QU QT QdG Qxp QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.

Import Qaie Qhx QrR Qq0 QagP.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import Qaa6.

Import Qaub Qayo.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.

Import Qa8 QGC QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.



Import QbeT QaMV QaOz.
Import Qbxs Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa Qbbp.
Import Qbbq.
Import Qaub.
Import Qbn7.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import option.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qbbp Qb7a Qbbq QbeT Qb7b QaRj QbZZ Qb7c Qbxs.
Import QaVa Qbxt.

Import Qbn7 Qb7d QbeT Qbxt.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qcgy.

Import QbA1 Qb6L Qbxl Qayo.
Import QaOA.

Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Lemma append_floor:Qv3.floor_ok (function_body guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem append_rated {F} C (s t:state 64 F)parent entry cursor rv (P:footprint) k:reserve_price<=C*16 ->
mapped s ->frame_record parent ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
owned_merge_log s parent P ->has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_log_append) s=Some k ->
owned_merge_log t parent P /\k+C*room t<=128+C*room s /\has_heap t.
Proof.
intros Rate M Fr H Hi Band PubP Own E Log Run W.
destruct(append_owned_log s t parent entry cursor rv P M Fr H Hi Band PubP Own E Log Run)as(Post & _).
split;[exact Post|].
assert(Hs:has_heap s) by(exists 0,cursor;split;[exact H|change(w2n heap_limit)with 2952790016 in Hi |-*;lia]).
destruct(Qv3.floor_room _ s t _ append_floor M Hs Run eq_refl)as(Drop & Ht);split;[|exact Ht].
destruct Own as(l & data & count & cap & Pub & Words & Floor & Pos & Head & Fit & Top & Sep).
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n l+24<=w2n parent)in Pos;clear -Pos Roof Top;lia).
destruct(count<?cap)eqn:Spare.
- apply N.ltb_lt in Spare;pose proof(append_spare s t parent l data count cap rv k M E Pub Words Spare ltac:(change(dimword 64)with 18446744073709551616 in *;lia) Run W)as Q;nia.
- pose proof(append_any _ _ _ _ M Run ltac:(discriminate) W)as Q.
destruct(Qadu.log_append_growth s t parent l cursor count cap rv M E Pub (proj1(proj2 Words)) (proj2(proj2 Words)) Fit Size H Hi Run)as(stop & Hst & Lo & Up).
rewrite Spare in Lo.
rewrite(room_at s cursor H Hi),(room_at t stop Hst Up).
assert(16<=16*cap) by lia;clear -Rate Q Lo Up H0;nia.
Qed.
Theorem rated_backedge {F} C (start x t:state 64 F)parent hp (P:footprint) k:reserve_price<=C*16 ->
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_loop_body x ->owned_merge_log x parent P ->
evaluate(log_loop_body,x)=(None,t) ->source_work statement_steps log_loop_body x=Some k ->
owned_merge_log t parent P /\k+C*room t<=150+C*room x /\has_heap t.
Proof.
intro Rate;
intros M Fr Ev Hp Limit Band Pub At Owned Run W.
destruct(normal_sequence_work _ _ _ _ _ Run W)as(y & i & h & Go & Iw & Step & Hw & ->).
destruct(discard_returned_grade _ _ _ _ _ Go Iw)as(vs & body & ls & rt & rv & z & j & Args & Look & Body & Work & -> & ->).
lazymatch type of Go with evaluate(panLang.Call _ ?f ?args,x)=_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;exact(conj Args(conj Look(normal_call_has_clock _ _ _ _ _ Go)))) end.
assert(Site:=reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).

destruct(append_rated C en z parent entry cursor rv P j Rate Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia) Pub Owned Earg Lg Body Work)as(Post & Price & Heap).
destruct(assign_none _ _ _ _ Step)as(v & _ & ->).
split;[exact Post|].
split;[|exact Heap].
rewrite source_work_unfold in Hw;cbn [work_layer] in Hw;injection Hw as <-.
change(1+(8+j)+4+C*room z<=150+C*room en).
lia.
Qed.
 
Lemma push_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "lst_push"))=Some(function_body guestFn_lst_push).
Proof. vm_compute;reflexivity. Qed.
Lemma append_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "log_append"))=Some(function_body guestFn_log_append).
Proof. vm_compute;reflexivity. Qed.
Definition push_call (f:funname):bool:=name_eqb f (strlit "lst_push").
Definition append_call (f:funname):bool:=name_eqb f (strlit "log_append").
Lemma push_free {F} f (vs:list(panSem.v 64)) b ls rt:push_call f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@QaKm.excludes_tag evm_tag F b.
Proof.
intros A L;unfold push_call in A;destruct(name_eqb_spec f (strlit "lst_push"))as[->|];[|discriminate A];rewrite(Qcr7.body_at _ _ _ _ _ _ push_code L).
refine(@QaKm.avoids_exception_sound evm_tag Qcr7.grow_calls (@Qcr7.grow_calls_free) F _ _);vm_compute;reflexivity.
Qed.
Lemma append_free {F} f (vs:list(panSem.v 64)) b ls rt:append_call f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@QaKm.excludes_tag evm_tag F b.
Proof.
intros A L;unfold append_call in A;destruct(name_eqb_spec f (strlit "log_append"))as[->|];[|discriminate A];rewrite(Qcr7.body_at _ _ _ _ _ _ append_code L).
refine(@QaKm.avoids_exception_sound evm_tag push_call (@push_free) F _ _);vm_compute;reflexivity.
Qed.
Lemma row_free {F}:@QaKm.excludes_tag evm_tag F log_loop_body.
Proof. refine(@QaKm.avoids_exception_sound evm_tag append_call (@append_free) F _ _);vm_compute;reflexivity. Qed.
Lemma row_alive_none {F} (s t:state 64 F) r:mapped s ->evaluate(log_loop_body,s)=(r,t) ->alive r=true ->r=None.
Proof.
intros M E A;pose proof(falls_through_sound log_loop_body ltac:(vm_compute;reflexivity) _ _ _ E)as X;destruct r as[[]|];try discriminate A;try reflexivity;try(exfalso;exact X).
cbn [alive] in A;destruct(name_eqb_spec m evm_tag)as[->|];[|discriminate A];destruct(row_free s t _ (proj1 M) E).
Qed.
 
Local Abbreviation i:=(strlit "i").
Local Abbreviation x:=(strlit "p").
Local Abbreviation b:=(@Var 64 Local x).
Local Abbreviation w:=(8%N).
Local Abbreviation body:=log_loop_body.
Local Abbreviation g:=log_loop_guard.
Definition scan_steps:N:=4+155*record_cap 8.
Lemma alive_turns {F} C (inv:state 64 F ->N ->Prop) p e c:
(forall st m v u j,inv st m ->eval st e=Some(ValWord v) ->v<>n2w 0 ->0<clock st ->evaluate(p,dec_clock st)=(None,u) ->source_work statement_steps p (dec_clock st)=Some j ->
exists n,n<m /\inv u n /\j+C*room u<=c+C*room st) ->
(forall st m r u,inv st m ->evaluate(p,dec_clock st)=(r,u) ->alive r=true ->r=None) ->(forall st m,inv st m ->has_heap st) ->
forall m s,inv s m ->alive_at C s (While e p) (statement_steps (While e p)+(statement_steps (While e p)+c)*m).
Proof.
intros Step Only Heap m;induction m as [m IH] using (well_founded_induction N.lt_wf_0);intros s I0 r t k E Nt W A.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:Ev;[|injection E as <- <-;discriminate A].
destruct v as[[v]| |];try(injection E as <- <-;discriminate A).
destruct(bool_decide(v=n2w 0)) eqn:Z;cbn [negb andb] in *.
- injection W as <-;injection E as <- <-;split;[nia|exact(Heap s m I0)].
- assert(Nz:v<>n2w 0) by(intro X;pose proof(proj2 (bool_decide_spec (v=n2w 0)) X);congruence).
destruct(N.eqb_spec (clock s) 0)as[C0|C0];cbn [negb] in *;[injection E as <- _;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u] eqn:Q.
rewrite <-?source_work_unfold in W;destruct(source_work_total statement_steps p (dec_clock s))as[j Jq];rewrite Jq in W.
assert(On:o=None).
{ refine(Only s m o u I0 Q _);destruct o as[[]|];try reflexivity;injection E as <- _;exact A. }
subst o;cbn [repeats_loop] in W.
destruct(Step s m v u j I0 Ev Nz ltac:(lia) Q Jq)as(n & Lt & Iu & Pay).
destruct(source_work_total statement_steps (While e p) u)as[h Hh].
change(source_work statement_steps (While e p) u)with(source_work statement_steps (While e p) u) in W;rewrite Hh in W.
assert(Qk:statement_steps (While e p)+(j+h)=k) by(injection W as X;lia).
destruct(IH n Lt u Iu r t h E Nt Hh A)as(X & Y);split;[|exact Y].
assert((statement_steps (While e p)+c)*(n+1)<=(statement_steps (While e p)+c)*m) by(apply N.mul_le_mono_l;lia).
clear -Qk X Pay H;lia.
Qed.
Theorem scan_alive {F} C (start s:state 64 F)parent hp (P:footprint):reserve_price<=C*16 ->
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_while s ->owned_merge_log s parent P ->has_heap s ->alive_at C s log_while scan_steps.
Proof.
intros Rate M0 Fr Ev Hp Lim Band Pub Site Own Hs.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Must:must i body=Some(x,b,w))by reflexivity.
assert(Fixed:framed x body=true)by reflexivity.
assert(Stp:framed_stride i body=Some 1)by reflexivity.
assert(Pos:0<w)by lia.
assert(Small:w<=2^62)by(vm_compute;discriminate).
assert(Q:(exists j,has_word s i j) \/eval s g=None).
{ change ((exists j,has_word s i j) \/eval s (Cmp Less (Var Local i) (Var Local (strlit "n")))=None);unfold has_word;cbn [eval];destruct(FLOOKUP (locals s) i) as [[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as [(j0 & I0)|Q].
2:{ intros r t k E _ _ A;unfold log_while in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Q in E;injection E as <- <-;discriminate A. }
set(near:=fun j:N=>base_name b=Some x /\near_base s b (j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<record_cap w).
{ intros m All;destruct(All 0 ltac:(lia)) as (_ & a & A & _).
refine(record_room (a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J) as (_ & a' & A' & N);rewrite A in A';injection A' as <-.
replace(a+j0*n2w w+n2w (j*w))%w with (a+(j0+n2w j)*n2w w)%w;[exact N|exact(record_address a j0 j w)]. }
set(inv:=fun (st:state 64 F) (m:N)=>exists v,has_word st i (j0+n2w v)%w /\v<=record_cap w /\(forall j,j<v ->near j) /\mapped st /\FLOOKUP (locals st) x=FLOOKUP (locals s) x /\reached incorporate_success_call start log_while st /\owned_merge_log st parent P /\has_heap st /\m=record_cap w-v).
refine(alive_more C s _ _ _ (alive_turns C inv body g 151 _ _ _ (record_cap w-0) s _) _).
- intros st m z u j (v & Idx & Le & Done & Map & Dt & At & Owned & Hst & ->) Test NZ Fuel Run J.
pose proof(framed_stride_sound _ _ _ Stp (dec_clock st) _ Idx) as Next;rewrite Run in Next.
assert(Rv:near v).
{ destruct(must_near i _ body (dec_clock st) u x b w Map Idx Must Run) as [Bn N];split;[exact Bn|exact(near_moves (dec_clock st) s b x _ w Bn Dt N)]. }
assert(Lt:v<record_cap w) by (apply Enough;intros jj JJ;destruct(N.eq_dec jj v) as [->|D];[exact Rv|apply Done;lia]).
assert(Here:reached incorporate_success_call start body (dec_clock st))by
exact(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ _ Test NZ ltac:(lia))).
destruct(rated_backedge C _ _ _ _ _ _ j Rate M0 Fr Ev Hp Lim Band Pub Here Owned Run J)as(NextOwn & Pay & Hu).
change(room(dec_clock st))with(room st)in Pay.
exists(record_cap w-(v+1));split;[lia|split;[|lia]].
exists(v+1);split;[rewrite record_next;exact Next|].
split;[lia|split;[intros j0' J0;destruct(N.eq_dec j0' v) as [->|D];[exact Rv|apply Done;lia]|]].
split;[exact(mapped_preserved _ _ _ _ Run Map)|split].
+ rewrite <-Dt;exact(framed_sound _ _ Fixed (dec_clock st) u None Run ltac:(cbn;auto)).
+ split;[exact(reached_child _ _ _ _ _ _ At (while_next_run _ _ _ _ _ _ Test NZ ltac:(lia) Run (or_introl eq_refl)))|auto].
- intros st m r u (v & _ & _ & _ & Map & _) Run A;exact(row_alive_none (dec_clock st) u r Map Run A).
- intros st m (v & _ & _ & _ & _ & _ & _ & _ & Hst & _);exact Hst.
- exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|auto 9]]].
- change(statement_steps(While g body))with 4;unfold scan_steps;lia.
Qed.
End QbEY.

Module Qc6r.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo QaVb.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option (N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list rate_row.
Variable R:list rate_row.
Variable Mk:prog 64 ->option N.
Fixpoint has_mark (p:prog 64):bool:=match Mk p with Some _=>true|None=>match p with
| Seq a b|If _ a b=>orb (has_mark a) (has_mark b)
| Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>has_mark a
| _=>false end end.
Fixpoint mwalk fuel (l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match (if lethal p then Some 0 else if orb (special (alloc_row::R) p) (has_mark p) then match p with
| Seq a b=>match Mk p with Some n0=>plus (Some 1) (plus (Some n0) (mwalk fuel [] b))|None=>if is_copy a then plus (Some 1) (plus (flat_part T X l a) (option_map (fun n=>n-C) (mwalk fuel (stay a l) b))) else plus (Some 1) (plus (mwalk fuel l a) (if gone l a then Some 0 else mwalk fuel (behind a l) b)) end
| If e a b=>let g:=flat (range l e) in plus (Some (statement_steps p)) (if snd g=?0 then mwalk fuel (refine e false l) b else if 1<=?fst g then mwalk fuel (refine e true l) a else
match mwalk fuel (refine e true l) a,mwalk fuel (refine e false l) b with Some x,Some y=>Some (N.max x y)|_,_=>None end)
| Dec x _ e q=>plus (Some (statement_steps p)) (mwalk fuel (setr x (range l e) l) q)
| DecCall x sh f args q=>plus (Some (statement_steps p)) (match rate_of R f (List.map (range l) args) with Some n=>plus (Some n) (mwalk fuel (rdrop x l) q)|None=>
if floor_ok (DecCall x sh f args panLang.Skip) then plus (option_map fst (T f (List.map (range l) args))) (option_map (fun n=>n-C*gap_of f l args) (mwalk fuel (rdrop x l) q)) else None end)
| panLang.Call kind f args=>if negb (evm_handler kind) then walk C T X P fuel l p else if writes_other_heap p then plus (Some (statement_steps p)) (plus (rate_of R f (List.map (range l) args)) (match kind with Some(_,Some(_,(_,h)))=>mwalk fuel [] h|_=>Some 0 end)) else None
| _=>flat_part T X l p end else flat_part T X l p) with Some n=>Some n|None=>flat_part T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->reached_row root start f args out.
Hypothesis Xs:loops_reached root start X.
Local Abbreviation alive_row:=(QaVb.alive_row C root start).


Hypothesis Ps:List.Forall (rate_holds C root start) P.
Hypothesis Rs:List.Forall alive_row R.
Hypothesis Mks:forall a b n (s:state 64 F),Mk (Seq a b)=Some n ->reached root start (Seq a b) s ->mapped s ->has_heap s ->alive_at C s a n.
Lemma row_marked f es n vs body ls sh (s:state 64 F) l:rate_of R f (List.map (range l) es)=Some n ->reached root start body (set_locals ls (dec_clock s)) ->mapped s ->has_heap s ->knows s l ->
extra.OPT_MMAP (eval s) es=Some vs ->lookup_code guest_table f vs=Some (body,(ls,sh)) ->alive_at C (set_locals ls (dec_clock s)) body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V) as A.
unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b sh']]|] eqn:D;[|discriminate L].
destruct(andb _ _) eqn:Cc;[|discriminate L];injection L as <- <- <-;apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map (shape_of (a:=64)) vs).
{ clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as [|[g [pats k]] r Hd Hr IH];cbn [rate_of] in Q;[discriminate Q|].
destruct(name_eqb_spec f g) as [->|Df];cbn [andb] in Q;[|exact(IH Hr Q)].
destruct(QM1.fits _ pats) eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D (set_locals _ (dec_clock s)) vs Rb M H eq_refl Shp (fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_marked l p n (s:state 64 F):flat_part T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->alive_at C s p n.
Proof. intros Q Re M H K;destruct(flat_paid T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(alive_flat C s p n Fl M H B). Qed.
Theorem mwalk_ok fuel:forall p l n (s:state 64 F),mwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->alive_at C s p n.
Proof.
induction fuel as [|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn [mwalk] in Q].
lazymatch type of Q with (match ?w with Some _=>_|None=>_ end)=_=>destruct w as [m0|] eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(leaf_marked l p n s Q Re M H K)] end.
destruct(lethal p) eqn:Le.
{ injection Q as <-;destruct p;try discriminate Le;apply alive_raise;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(orb (special (alloc_row::R) p) (has_mark p)) eqn:Sp;[|exact(leaf_marked l p n s Q Re M H K)].
clear Sp;destruct p as [|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_marked l _ n s Q Re M H K).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply alive_dec;intros v V Shp.
refine(IH _ _ _ _ Q (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H _);exact(knows_set s l _ _ v K (range_sound s l K _ v V)).
- destruct(Mk (Seq p1 p2)) as [n0|] eqn:Mq.
{ apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & [= <-] & Qb & ->).
apply alive_seq;[exact(Mks _ _ _ s Mq Re M H)|intros u E Hu].
exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_none _ u)). }
destruct(is_copy p1) eqn:Cp;apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
+ destruct(mwalk fuel _ p2) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
destruct(flat_paid T X root start Ts Xs l p1 a s Qa (reached_child _ _ _ _ _ _ Re (seq_left_run p1 p2 s)) M K) as [B Fl].
apply alive_copy;[exact M|exact H|exact Fl|exact B|intros u E;exact(copy_grows s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_stay p1 l s u K E)).
+ apply alive_seq;[exact(IH _ _ _ _ Qa (reached_child _ _ _ _ _ _ Re (seq_left_run p1 p2 s)) M H K)|intros u E Hu].
destruct(gone l p1) eqn:Gn;[destruct(gone_leaves p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_behind p1 l s u K E)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply alive_if;intros w V.
pose proof(range_sound s l K _ _ V) as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V) as Kr;pose proof(reached_child _ _ _ _ _ _ Re (branch_run _ _ _ s w V)) as Edge.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in *.
+ apply bool_decide_spec in Z;subst w;change(w2n (n2w 0:word 64)) with 0 in Rg.
destruct(N.eqb_spec (snd (flat (range l e))) 0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1 (fst (flat (range l e))));[lia|].
destruct(mwalk fuel _ p1) as [a|];[|discriminate Q];destruct(mwalk fuel _ p2) as [b|] eqn:Qb;[|discriminate Q];injection Q as <-.
exact(alive_more C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+ assert(W1:1<=w2n w) by (destruct(N.eq_dec (w2n w) 0) as [Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2 (bool_decide_spec _) eq_refl) in Z;discriminate Z|lia]).
destruct(N.eqb_spec (snd (flat (range l e))) 0);[lia|].
destruct(N.leb_spec 1 (fst (flat (range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(mwalk fuel _ p1) as [a|] eqn:Qa;[|discriminate Q];destruct(mwalk fuel _ p2) as [b|];[|discriminate Q];injection Q as <-.
exact(alive_more C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(evm_handler kind) eqn:Hk;cbn [negb] in Q;[|exact(alive_paid C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with (if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q] end.
apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
apply alive_call;[exact M| |exact Pure| |].
+ intros body ls rt En;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(row_marked _ _ a vs body ls rt s l Qa (reached_child _ _ _ _ _ _ Re (called_run _ _ _ s body ls rt En)) M H K V L).
+ intros dst tag key hd ->;cbn [evm_handler] in Hk;destruct(name_eqb_spec tag evm_tag);[assumption|discriminate Hk].
+ intros dst tag key hd en -> Step Me He;exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re Step) Me He (knows_none _ en)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->).
assert(Cont:forall b,mwalk fuel (rdrop y l) p=Some b ->forall en,child_run (DecCall y sh f args p) s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->alive_at C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re Step) Me He (other_locals l y s en K Oth)). }
destruct(rate_of R _ _) as [a0|] eqn:Rt.
+ apply plus_some in Q as (a & b & [= <-] & Qb & ->);apply alive_bind;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(row_marked _ _ a0 vs body ls rt s l Rt (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M H K V L).
+ destruct(floor_ok _) eqn:Fl;[|discriminate Q];apply plus_some in Q as (a & b & Qa & Qb & ->).
destruct(T _ _) as [[a1 ret]|] eqn:Tq;[|discriminate Qa];cbn [option_map fst] in Qa;injection Qa as <-.
destruct(mwalk fuel _ p) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
apply alive_bind_flat;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
* intros body ls rt En r t k E Nt W;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(proj1 (reached_paid root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M K eq_refl V L E Nt W)).
* intros body ls rt v z En E Fr;unfold gap_of.
destruct(name_eqb_spec f alloc_name) as [->|_];[|lia].
destruct args as [|e0 [|? ?]];try lia.
destruct(eval s e0) as [[[w]| |]|] eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev) as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev (proj1 Rg) En E). }
all:exfalso;clear -En Ev M;destruct En as (vs & V & L & _);cbn [extra.OPT_MMAP] in V;rewrite Ev in V;first[discriminate V|injection V as <-;
rewrite (proj1 M) in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _) eqn:Cc in L;[apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
 
Definition next_marked fuel (a:mlstring*list rng):list rate_row:=match FLOOKUP guest_table (fst a) with None=>R|Some (ps,(p,_))=>match mwalk fuel (List.combine (List.map fst ps) (snd a)) p with None=>R
| Some n=>if andb (distinct (List.map fst ps)) (Nat.eqb (List.length ps) (List.length (snd a))) then (fst a,(snd a,n))::R else R end end.
Lemma next_marked_ok fuel a:List.Forall alive_row (next_marked fuel a).
Proof.
unfold next_marked;destruct(FLOOKUP guest_table (fst a)) as [[ps [p sh]]|] eqn:D;[|exact Rs].
destruct(mwalk fuel _ p) as [n|] eqn:Q;[|exact Rs];destruct(andb _ _) eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as [Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn [fst snd] in *;rewrite D in D';injection D' as <- <- <-.
refine(mwalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_marked C T X P Mk fuel l R:list rate_row:=List.fold_left (fun R a=>next_marked C T X P R Mk fuel a) l R.
Lemma fold_marked_ok {F:Type} root (start:state 64 F) C T X P Mk fuel l:(forall f args out,T f args=Some out ->reached_row root start f args out) ->loops_reached root start X ->List.Forall (rate_holds C root start) P ->
(forall a b n (s:state 64 F),Mk (Seq a b)=Some n ->reached root start (Seq a b) s ->mapped s ->has_heap s ->alive_at C s a n) ->
forall R,List.Forall (alive_row C root start) R ->List.Forall (alive_row C root start) (fold_marked C T X P Mk fuel l R).
Proof. intros Ts Xs Ps Mks;induction l as [|a l IH];intros R E;[exact E|unfold fold_marked in *;cbn [List.fold_left];apply IH;exact(next_marked_ok C T X P R Mk root start Ts Xs Ps E Mks fuel a)]. Qed.
End Qc6r.

Module Qcr8.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW.
Import QrC Qpu Qas8 QcE Qpz Qgz QcS Qad QaD Qat QaC QaM.
Import QRA Qi1 QlB Qae Qaj Qft Qkl QY.
Import QanL Qba.
Import QkD Qac.
Import QaEU QbN5 Qa7R Qa3K QxJ QqM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbqK QbcU Qcrq QHN Q5g QtT.
Import QcH9 QbES Q1W Qq1 QbOk QUK QbB QMF Qba.
Definition short_walk_price:N:=4+46*(2+4194304).
Theorem short_walk {F}(s t:state 64 F) nodes bits (next:word 64) tag root d k:
linked_nodes s nodes bits (fun i=>0<w2n i<w2n next) tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d ->w2n d<=w2n bits ->has_word s (strlit "n") root ->
(root=n2w 0 \/0<w2n root<w2n next) ->w2n next<=4194304 ->
evaluate(insert_loop,s)=(None,t) ->source_work statement_steps insert_loop s=Some k ->k<=short_walk_price.
Proof.
intros O B D Cut I L Small E W.
assert(Tick:clock s<=2+4194304+clock t).
{ destruct L as[->|L].
- rewrite insert_shape,evaluate_eqn in E;cbn [evaluate_body cursor_guard eval]in E;rewrite I in E.
cbn [ValWord word_cmp]in E;destruct(bool_decide _)eqn:Z in E;[injection E as <-;lia|vm_compute in Z;discriminate].
- pose proof(linked_insert_ticks s nodes bits next tag root d _ t O B D Cut I L E ltac:(discriminate));lia. }
destruct(loop_work_bound statement_steps (cursor_guard (strlit "n")) insert_body 42 (proj2 insert_prices) s) as (j & Loop & Bound).
pose proof(source_work_loop _ _ _ _ _ Loop) as Work.
change (source_work statement_steps insert_loop s=Some j) in Work;rewrite W in Work;injection Work as <-.
rewrite <-insert_shape in Bound;rewrite (proj1 insert_prices),E in Bound;cbn [snd] in Bound;unfold short_walk_price;lia.
Qed.
Theorem scratch_setup_credit {F} (s t:state 64 F) tail nodes root ret k bits (idx:word 64) tag d:
linked_nodes s nodes bits (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->has_word s (strlit "d") d ->w2n d<=w2n bits ->
mapped s -> eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (insertion_setup tail) s=Some k ->
exists (u fin:state 64 F) h, mapped u /\ state_frame u=state_frame s /\
FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\
FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work statement_steps tail u=Some h /\ room t=room fin /\ k<=13+short_walk_price+h.
Proof.
intros O Live Small D Cut M Nodes Root E W.
destruct (decl_credit _ _ _ _ _ _ _ _ E W) as (n & last & a & Read & Body & A & R1 & ->).
change (eval s (table_slot 40)=Some n) in Read;rewrite Nodes in Read;injection Read as <-.
destruct (decl_credit _ _ _ _ _ _ _ _ Body A) as (zero & next & b & [= <-] & More & B & R2 & ->).
destruct (decl_credit _ _ _ _ _ _ _ _ More B) as (i & fin & c & Read & Run & C & R3 & ->).
change (eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=Some i) in Read.
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by (unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct (returned_seq_grade _ _ _ _ _ _ (@insert_walk_no_return F) Run C) as (u & j & h & Loop & J & End & H & ->).
pose proof(short_walk entry u nodes bits idx tag root d j O
ltac:(unfold entry,walk_entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(unfold entry,walk_entry;repeat(apply bind_other;[discriminate|]);exact D) Cut
(bind_same _ _ _) Live Small Loop J)as Cost.
pose proof (proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
pose proof (proj1(walk_preserves_sound (strlit "value") insert_loop eq_refl entry u _ Loop) I) as Val.
unfold walk_observation in Obs,Val;pose proof (f_equal fst Obs) as Frame;pose proof(f_equal snd Obs) as Table;pose proof(f_equal snd Val) as Value;cbn [fst snd] in Frame,Table,Value.
unfold entry,walk_entry in Table,Value;cbn [set_var set_locals locals] in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(mapped_preserved _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change (5+(2+(5+(1+(j+h))))<=13+short_walk_price+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map (fun p=>8+p+(13+short_walk_price)+(1300+96*copy_units size)) (first_difference_price size).
Theorem scratch_new_key_credit {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap root value ret k price tag:
linked_nodes s nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s (strlit "klen") (n2w size) -> size*8<dimword 64 ->
leaf_table_slot s tab 56 root -> node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
scratch_insert_fee size=Some price ->
evaluate(new_key_insertion,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps new_key_insertion s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros O Live Small M T V K Wbit (Dr & R) Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct (first_difference_price size) as [p|] eqn:Price;try discriminate Quote.
change (Some(8+p+(13+short_walk_price)+(1300+96*copy_units size))=Some price) in Quote.
assert (P:price=8+p+(13+short_walk_price)+(1300+96*copy_units size)) by congruence.
destruct (difference_credit _ _ _ _ _ _ _ M K Wbit Price E W) as
(cont & z & d & j & Same & D & Bound & Map & Setup & J & R1 & Search).
set (st:=set_clock (clock cont) (set_var (strlit "d") (ValWord d) s)) in *.
assert (Ts:has_word st (strlit "t") tab) by (unfold st,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dn & N) & _).
rewrite Same in Setup,J,D,Map.
destruct (scratch_setup_credit st z insertion_allocations nodes root ret j (n2w size*n2w 8)%w idx tag d O Live Small D ltac:(rewrite word_mul_n2w,w2n_n2w,N.mod_small;assumption) Map
(header_read_at st tab 40 nodes Ts Dn N) (header_read_at st tab 56 root Ts Dr R) Setup J)
as (u & fin & h & Mu & Frame & Tu & Vu & Alloc & H & R2 & Prefix).
change (state_frame u=state_frame s) in Frame.
assert (Mem:memory u=memory s) by exact(f_equal (@memory 64 F) Frame).
assert (Dom:memaddrs u=memaddrs s) by exact(f_equal (@memaddrs 64 F) Frame).
assert (Globals:globals u=globals s) by exact(f_equal (@globals 64 F) Frame).
assert (Tu':has_word u (strlit "t") tab) by (unfold has_word;rewrite Tu;exact Ts).
assert (Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value)) by (rewrite Vu;unfold st;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Hu:node_header u tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell in *;rewrite Mem,Dom;exact Head).
assert (Lu:apart_insertion_layout u tab keys nodes order pos size stride cap) by
(unfold apart_insertion_layout,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;exact Layout).
destruct (fits_of_bounds cap stride Cap Wide)as(Fit & Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;exact Low).
pose proof Lu as(_ & _ & _ & _ & Sz & _ & (D0 & Len) & _).
pose proof(scratch_pair_credit u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu
ltac:(unfold heap_ptr_at;rewrite Globals;exact Hp) Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia) Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate) as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End Qcr8.

Module QdLl.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Import QbES Q1W.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW Qba.
Import QrC Qpu Qas8 QcE Qpz Qgz QcS Qad QaD Qat QaC QaM Qac.
Import QRA Qi1 QlB Qae Qaj Qft Qkl QY.
Import QaEU QaUe QkD QqM QanL QdG Qm5 Qjt QgT.
Import QEW Qa3K QbqK QxJ Qv3.
Import Qblu Qcr8 QbcU QHN.
Definition scratch_compare_fee size:=
match scratch_insert_fee size with Some rest=>set_compare_price size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap root value ret k price tag:
linked_nodes s nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s (strlit "klen") (n2w size) -> size*8<dimword 64 ->
leaf_table_slot s tab 56 root -> node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
scratch_compare_fee size=Some price ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps set_comparison s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct (scratch_insert_fee size) as [rest|] eqn:R;try discriminate Quote.
assert (Fit:size+32<dimword 64) by (change (dimword 64) with 18446744073709551616 in *;lia).
eapply (compare_credit s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia]) M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set (cont:=set_clock fuel (set_var (strlit "eq") val s)) in *.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest tag Link Live (proj2 Num) M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QdLl.

Module Qcr9.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Import QbES Q1W.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft Qkl QY.
Import QaEU QaUe QkD QanL QdG Qm5 Qjt QgT.
Import QEW Qdt Qhf Qpz Qi1 Qgz Qj2.
Import Qa3K Qa7R Qblu QxJ Qv3 QqM.
Import QbqL QbcU QbA2 QdLl QHN QtT QDt.
Lemma scratch_publish_credit {F} (s t:state 64 F) tab heap idx size stride cap ret k rate:
96<=rate ->
mapped s -> has_word s (strlit "t") tab -> node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> leaf_table_slot s tab 0 (n2w size) ->
cap<dimword 64 -> size+32<dimword 64 -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> source_work statement_steps first_insert_arm s=Some k ->
k+rate*room t<=655+96*copy_units size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim [Dom Cell] Small Size Fits Large E W.
destruct (bind_credit _ _ _ _ _ _ _ _ _ E W) as (vs & b & ls & rt & val & z & u & j & h & A & L & Call & J & Tail & H & Last & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A.
destruct (FLOOKUP (locals s) (strlit "key")), (FLOOKUP (locals s) (strlit "value"));try discriminate A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 Map),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in * end.
pose proof (scratch_leaf_credit entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate) as Bound.
pose proof (mapped_preserved _ _ _ _ Call (Map:mapped entry)) as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(normal_quote_sound no_prices empty_prices_sound _ _ publish_price st _ _ _ Mz Tail ltac:(discriminate) H) as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(floor_room (function_body guestFn_htab_new_leaf) entry z _ ltac:(vm_compute;reflexivity) Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(floor_room q st u _ ltac:(vm_compute;reflexivity) Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*copy_units size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=
option_map (fun comparison=>18+180355139+
N.max (5+(655+96*copy_units size)) (6+comparison))
(scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap root value ret k price tag:
linked_nodes s nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_table_slot s tab 56 root ->
node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
scratch_set_fee size=Some price ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_set) s=Some k -> forall rate,96<=rate -> k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct (scratch_compare_fee size) as [cmp|] eqn:Cmp;try discriminate Quote.
change (Some(18+180355139+N.max (5+(655+96*copy_units size)) (6+cmp))=Some price) in Quote.
assert (P:price=18+180355139+N.max (5+(655+96*copy_units size)) (6+cmp)) by congruence.
pose proof Layout as (_ & _ & _ & Width & _ & _ & Len & _).
pose proof(fits_of_bounds cap stride Cap Wide)as Fits.
assert (Small:cap<dimword 64 /\ size+32<dimword 64 /\ size*8<dimword 64) by (change (dimword 64) with 18446744073709551616;split;[lia|split;nia]).
destruct (decl_credit _ _ _ _ _ _ _ _ E W) as (len & u & a & Read & Body & A & R1 & ->).
change (eval s (table_arg 0)=Some len) in Read;rewrite (header_read_at s tab 0 _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct (decl_credit _ _ _ _ _ _ _ _ Body A) as (v & mid & b & _ & B & J & R2 & ->).
lazymatch type of B with evaluate(_,?st)=_=>set (before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (bind_credit _ _ _ _ _ _ _ _ _ B J) as (vs & body & ls & sh & val & z & u2 & j & h & Args & L & Call & Cost & Tail & H & R3 & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Tb in Args;destruct (FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change (code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Price:j<=180355139).
{ pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(lookup_ticks entry z tab (n2w size) nodes root idx tag val ltac:(reflexivity) Len Ns Root Link Live (proj1 Num) Call)as Tick.
refine(local_price _ (1+4194304) _ entry z _ _ _ _ Call Cost);[vm_compute;reflexivity|lia]. }
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct (decl_credit _ _ _ _ _ _ _ _ Tail H) as (keyptr & last & h1 & _ & End & H1 & R4 & ->).
lazymatch type of End with evaluate(_,?st)=_=>set (st0:=st) in * end.
assert (Mem:memory st0=memory s) by exact(f_equal (@memory 64 F) Frame).
assert (Dom:memaddrs st0=memaddrs s) by exact(f_equal (@memaddrs 64 F) Frame).
assert (Gl:globals st0=globals s) by exact(f_equal (@globals 64 F) Frame).
assert (Map:mapped st0) by exact(mapped_preserved _ entry _ _ Call M).
assert (Ts:has_word st0 (strlit "t") tab) by (unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert (Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Len0:has_word st0 (strlit "klen") (n2w size)) by (unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Hu:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell in *;rewrite Mem,Dom;exact Head).
assert (Hp0:heap_ptr_at st0 heap) by (unfold heap_ptr_at;rewrite Gl;exact Hp).
assert (Slots:forall off w,leaf_table_slot s tab off w -> leaf_table_slot st0 tab off w) by (unfold leaf_table_slot,gas_cell;intros;rewrite Mem,Dom;assumption).
assert (Lu:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by (unfold apart_insertion_layout,leaf_table_slot,gas_cell in *;rewrite Dom,Mem;exact Layout).
assert (Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;exact Low).
assert(Li:linked_nodes st0 nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag)by
(unfold linked_nodes,valid_field,Qba.node_link in *;rewrite Mem,Dom;exact Link).
pose proof(branch_credit st0 last ret h1 (655+96*copy_units size) cmp rate
(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim (Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits))
(fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp tag Li Live Num Map Ts Vs Len0 (proj2(proj2 Small)) (Slots _ _ Root) Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate) End H1) as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change (5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End Qcr9.

Module QdLm.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft Qkl QY.
Import QaEU QaUe QkD QanL QdG Qm5 Qjt QgT.
Import QEW Qdt Qhf Qpz Qi1 Qgz Qj2.
Import Qa3K Qa7R Qblu QxJ Qv3 QqM.
Import QbqL QbcU QbA2 Qb6P QHN QtT QDt.
Import Qcr9 QaN.
Definition scratch_fee:N:=373309044.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p /\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F) tab keys nodes ord cap size stride value ret k rate:
cap<=4194304 ->deletion_ready s tab keys nodes ord cap size stride ->

mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps(function_body guestFn_htab_set)s=Some k ->
k+rate*room t<=scratch_fee+rate*room s.
Proof.
intros Origin (ks & ns & os & pos & next & root & tag & c & (Link & Head & Lay & Slot) & _ & _ & Shape & Next & _ & Min & Cap & Wide & _ & Sizes & Al & Hi & (heap & Hp & _ & Lim) & Place) M T V Rate E W.
assert(Pos:w2n pos<c)by(clear -Shape Min Next;destruct Shape as[(_ & _ & Z)|(_ & N)];lia).
assert(Lo:scratch_room s tab heap c).
{ pose proof Lay as((End & _ & _ & Apart & _) & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
split;[exact Hi|split;[exact End|exists ns;split;[exact Ns|split;[exact Al|split;[exact Apart|]]]]].
destruct Place as[(_ & _ & _ & _ & P)|(_ & _ & B & hp & Ptr & L & _)].
- left;exact P.
- rewrite Hp in Ptr;injection Ptr as <-;right;lia. }
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(destruct Shape as[(_ & A & _)|(A & _)];auto).
assert(Num:0<w2n next<=4194304).
{ split;[destruct Shape as[(A & _)|(A & _)];lia|].
destruct Place as[(_ & _ & _ & Eq & _)|(A & B & C & h & _ & U & L)].
- lia.
- assert(S20:20<=stride) by(pose proof Lay as(_ & _ & _ & Wid & _);clear -Sizes Wid;destruct Sizes as[-> | ->];lia).
pose proof(N.mul_le_mono_l _ _ (c+1) S20)as Mul.
change(2701131776<=w2n ks)in A;change(w2n h<=2952790016)in L;clear -A B C U L Mul Next;lia. }
destruct(scratch_sizes _ Sizes)as(p & P & Bound).
pose proof(scratch_set_credit s t tab heap next size stride ks ns os pos c root value ret k p tag Link Live Num M T V Slot Head Hp Lo Lim Min Next Pos Cap Wide Lay P E W rate Rate)as Cost.
exact(N.le_trans _ _ _ Cost (proj1 (N.add_le_mono_r _ _ _) Bound)).
Qed.
End QdLm.

Module Qcsa.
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
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.

Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Open Scope N_scope.
Import QtT QdLm QiK.
Definition scratch_setters {F} root (start:state 64 F):=forall u,
reached root start union_write_site u ->exists tab ks ns os c size stride,
code start=guest_table /\has_word start (strlit "dst") tab /\c<=4194304 /\deletion_ready u tab ks ns os c size stride /\ root=function_body guestFn_htab_union_into.
Theorem union_write_credit {F} root (start s t:state 64 F) k rate:
scratch_setters root start ->reached root start union_write_site s ->mapped s ->96<=rate ->
evaluate(union_write_site,s)=(None,t) ->
source_work statement_steps union_write_site s=Some k ->
k+rate*room t<=373309054+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")union_args(function_body guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(returned_discard_has_clock _ _ _ _ Run))]. }
destruct(P s At)as(tab & ks & ns & os & c & size & stride & Code & Dst & Origin & Ready & ->).
set(en:=set_locals ls(dec_clock s)) in *.
destruct(union_setter_arguments start en tab Code Dst (reached_child _ _ _ _ _ _ At (called_run _ _ _ _ _ _ _ Entry))) as(caller & key & val & _ & T & K & V & _).
destruct(source_work_total statement_steps (function_body guestFn_htab_set)en)as(j & J).
pose proof(deletion_set_credit en z tab ks ns os c size stride (Word val) rv j rate Origin Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold union_write_site in Work;rewrite source_work_unfold in Work;cbn [work_layer]in Work;unfold call_work in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite (proj2(N.eqb_neq _ _)(returned_discard_has_clock _ _ _ _ Run)),Exec,J in Work;injection Work as <-.
change (6+(j+0)+rate*room z<=373309054+rate*room en);lia.
Qed.
End Qcsa.

Module QcIO.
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
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.

Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Open Scope N_scope.
Import Qcsa QdG QqM.

Lemma select_credit {F} root (start s t:state 64 F) k rate:
scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->
evaluate(item_if,s)=(None,t) ->source_work statement_steps item_if s=Some k ->
k+rate*room t<=373309059+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
rewrite source_work_unfold in W;cbn [work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ union_write_site Skip s w G))as At.
destruct(negb _).
- rewrite <-source_work_unfold in W.
destruct(source_work_total statement_steps union_write_site s)as(j & J);rewrite J in W;injection W as <-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=373309059+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as <-;injection W as <-.
change(6+rate*room s<=373309059+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root (start s t:state 64 F) k rate:
scratch_setters root start ->reached root start item_seq s ->mapped s ->96<=rate ->
evaluate(item_seq,s)=(None,t) ->source_work statement_steps item_seq s=Some k ->
k+rate*room t<=373309064+rate*room s.
Proof.
intros P A M Rate E W;rewrite item_shape in A,E,W.
destruct(seq_done _ _ _ _ E)as(u & L & R).
rewrite source_work_unfold in W;cbn [work_layer]in W;rewrite L,<- !source_work_unfold in W.
destruct(source_work_total statement_steps item_if s)as(j & J).
destruct(source_work_total statement_steps item_advance u)as(h & H).
rewrite J,H in W;injection W as <-.
pose proof(select_credit root start s u j rate P (reached_child _ _ _ _ _ _ A(seq_left_run _ _ _)) M Rate L J).
pose proof(normal_quote_sound no_prices empty_prices_sound item_advance 4 eq_refl u _ _ h (mapped_preserved _ _ _ _ L M) R ltac:(discriminate) H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(assignments_keep_memory item_advance eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=373309064+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root (start s t:state 64 F) k rate:
scratch_setters root start ->reached root start item_binding s ->mapped s ->has_heap s ->96<=rate ->
evaluate(item_binding,s)=(None,t) ->source_work statement_steps item_binding s=Some k ->
k+rate*room t<=373309120+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite binding_shape in At,E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")] b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L (function_body guestFn_htab_item).
set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(_,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(item_seq,?st)]=>set (cont:=st) in * end.
destruct (evaluate(item_seq,cont)) as [o u] eqn:Q;injection E as -> <-.
destruct (source_work_total statement_steps (function_body guestFn_htab_item) entry) as (j & J);rewrite J in W.
destruct (source_work_total statement_steps item_seq cont) as (h & H);rewrite H in W;injection W as <-.
assert(C:reached root start item_seq cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C (mapped_preserved _ _ _ _ B M) Rate Q H).
pose proof(normal_quote_sound no_prices empty_prices_sound (function_body guestFn_htab_item) 53 eq_refl entry _ _ j M B ltac:(discriminate) J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(floor_room (function_body guestFn_htab_item) entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=373309120+rate*room s);lia.
Qed.
End QcIO.

Module Qb7f.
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
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.

Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Open Scope N_scope.
Import Qcsa QdG QqM.
Import QdQ Qcs QcIO QbgL QaIi QadR QcG Qyi Qf4.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less (Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard item_binding.
Theorem scan_credit {F} root (start s:state 64 F) count rate:
scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->
has_word s(strlit "cap")count ->has_word s(strlit "i")(n2w 0) ->
paid_at rate s union_scan (union_step+4+373309124*log_visits count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=item_binding).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun (st:state 64 F) fuel=>has_word st bound count /\
exists i,has_word st index_key i /\ fuel=signed_index count-signed_index i).
refine(paid_early_exit rate root start scan_guard body Inv 373309120 union_step _ _ _ (log_visits count) s A M H _).
- apply paid_flat;[vm_compute;reflexivity|].
intros x r t k _;exact(@normal_quote_sound F _ free_env _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E [->| ->] Work.
+ exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+ exfalso;exact(falls_through_sound body Falls _ _ _ E).
- intros st fuel flag res u _ Ms (Nval & i & Ival & ->) G NZ Live B Good.
change (eval st (Cmp Less (Var Local index_key) (Var Local bound))=Some(ValWord flag)) in G.
cbn [eval] in G;rewrite Ival,Nval in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G.
destruct (Z.ltb_spec (Zs i) (Zs count));[|injection G as <-;contradiction].
assert (Lt:signed_index i<signed_index count) by (pose proof (signed_index_Z i);pose proof (signed_index_Z count);lia).
destruct res as [res|];[destruct res;try lia;exfalso;exact (falls_through_sound body Falls _ _ _ B)|].
pose proof (nested_stride_sound index_key body 1 Stride (dec_clock st) i Ival) as Next;rewrite B in Next.
pose proof (signed_index_step i 1 (signed_index count) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate)) as Step.
exists (signed_index count-signed_index(i+n2w 1)%w);split;[lia|].
split;[unfold has_word;rewrite (framed_sound bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists (i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End Qb7f.

Module QdLn.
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
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.

Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Open Scope N_scope.
Import Qcsa QdG QqM.
Import QdQ Qcs QcIO QbgL QaIi QadR QcG Qyi Qf4.
Import lemmas.

Import Qb7f QL6 Qaid Qae.
Definition union_allowance n:=union_step+14+373309124*n+96*(1+w2n heap_limit).
Theorem union_credit_work {F}(s:state 64 F)src count n:
mapped s ->has_heap s ->scratch_setters counted_union_body s ->
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qf4.work_at s counted_union_body(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+373309124*n+96*(1+w2n heap_limit)).
replace(union_allowance n)with(declaration_work counted_union_body(1+(work+2)))
by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+373309124*n+96*(1+w2n heap_limit));unfold work;lia).
apply(declaration_work_sound counted_union_body s(1+(work+2)));intros cap A.
pose proof(list_field_value _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(sequence_work_at union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@normal_quote_sound F _ free_env(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached counted_union_body s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One (Const(n2w 0)) _ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:paid_at 96 entry union_scan (union_step+4+373309124*log_visits count)).
{ apply(scan_credit counted_union_body s entry count 96 P At M H ltac:(lia));
unfold entry,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B & _).
pose proof(log_visits_count count n Le Small).
destruct H as(low & Floor);pose proof(room_floor low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QNq QayX Qar QeM QcQ QjS QiK QaX Qam QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Q0H QadY QaH QuF QGf QjN Qay Qlp Qa0h QbAt Qaq Qg4 QbX QAg Qdg.

Import Qb6M.
End QdLn.

Module Qcsb.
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
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.

Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Open Scope N_scope.
Import Qcsa QdG QqM.
Import QdQ Qcs QcIO QbgL QaIi QadR QcG Qyi Qf4.
Import lemmas.

Import Qb7f QL6 Qaid Qae.
Import Qab Qac Qaa QtT QdLn QiK Qalf QQX.
Lemma live_setters {F}(s:state 64 F) tab ks ns os c size stride:
mapped s ->has_word s(strlit "dst")tab ->c<=4194304 ->deletion_ready s tab ks ns os c size stride ->
scratch_setters counted_union_body s.
Proof.
intros M Dst Origin Ready u At.
exists tab,ks,ns,os,c,size,stride;split;[exact(proj1 M)|split;[exact Dst|split;[exact Origin|split;[|reflexivity]]]].
change(deletion_ready (state_frame u) tab ks ns os c size stride).
refine(union_iteration_reached s (fun a=>deletion_ready a tab ks ns os c size stride) (proj1 M) _ union_write_site u Ready At eq_refl).
intros entry finish v R Run H.
destruct(union_setter_arguments s entry tab (proj1 M) Dst R)as(caller & key & val & _ & T & K & V & _).
exact(proj1(deletion_step entry finish tab ks ns os key c size stride (Word val) v H (path_mapped _ _ _ _ M R) T K V Run)).
Qed.
Definition scratch_union_price:=union_allowance deletion_limit.
Theorem scratch_union_work {F}(s:state 64 F) tab ks ns os c size stride src count:
mapped s ->has_word s(strlit "dst")tab ->c<=4194304 ->deletion_ready s tab ks ns os c size stride ->
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word count ->w2n count<=deletion_limit ->
Qf4.work_at s counted_union_body scratch_union_price.
Proof.
intros M Dst Origin Ready Src Cell Small.
refine(union_credit_work s src count deletion_limit M _ (live_setters s tab ks ns os c size stride M Dst Origin Ready) Src Cell Small eq_refl).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hpinfo & _).
destruct hpinfo as(hp & H & Bounds);exists 0,hp;split;[exact H|lia].
Qed.
End Qcsb.

Module Qcsc.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qdb QaM QaI Q4f Qab QaC Qag QaG Qam Qaq Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import QzM Qdv QlX.
Import Qa4u QHO QaK Qac.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqo Qbbj Qfu QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.

Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QaVZ QCc Qak0 QZK QEE Qagn QN QT QJ QbX QU QQ QY QeD Qqp QcG QadR QaF QaO Qai Qa41 Qaf Qaa Q2s Qbn Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z Qnu QaV Qay Qao Qa9 Qbf QdL.
Import Qany.
Import Qi3.
Import QbAt.
Import QbZA QbTG QbZB Qbxl QbA1 Qayo QbEY QxJ Qv3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem merge_read_alive C (u s:T):reserve_price<=C*16 ->
mapped u ->ready_logs u ->reached incorporate_success_call u (Seq log_while log_loop_tail) s ->has_heap s ->
alive_at C s log_while scan_steps.
Proof.
intros Rate Mp (parent & child & tab & hp & Ev & Kid & Own & Ptr & Lim & Fp & Fc & Below & T0 & T1) As Hs.
pose proof Fp as(_ & Up & _);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(refund_obligation2 u parent child Mp Ev Kid ltac:(lia) Fp s As)as Pre.
pose proof(repayment_keeps_owned_log u s parent _ Fp Pre Own)as Owns.

refine(scan_alive C _ _ parent hp (fun a=>a=(parent+n2w 88)%w) Rate Mp Fp Ev Ptr Lim _ eq_refl (reached_child _ _ _ _ _ _ As(seq_left_run _ _ _)) _ Hs).
- intros a ->;right;rewrite frame_slot_offset by lia;lia.
- exact(owned_log_weaken _ _ _ _ (fun a Read=>or_introl Read) Owns).
Qed.
Theorem logs_alive_in_rounds C:reserve_price<=C*16 ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call (set_clock k s0) frame_iteration s ->
forall en,reached frame_iteration s (Seq log_while log_loop_tail) en ->has_heap en ->alive_at C en log_while scan_steps).
Proof.
intro Rate;refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ loop_head_storage)(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories))))).
intros input ctxt s0 k (D & Open & Facts & Meter & _) s At en Inside Hs.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as Bs.
destruct(checked_pair_order (set_clock(k+2) s0) M Bs(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
set(start:=set_clock(k+2)s0)in *.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:driver_roots_from start(0+1))
by(intros q Late R;exact(payment_root_at_timed_exited input ctxt s0(k+2)(0+1)D (setter_tables_next _ _ Setters)
(proj1(completed_authorizations_up start 0(0+1) ltac:(lia) Auth)) (Tr _ U1 P1) U1 P1 q ltac:(lia)R)).
assert(Roots2:driver_roots_from start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(creation_heads_from_receipt input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(finish_facts_next input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:live_union_heads start).
{ intros head pre Hd Px On Late Op.
pose proof(path_clock_bound _ _ _ _(QeD.buffer_prefix_reached head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:stopped_union_heads start).
{ intros head pre Hd Px On Late Dn;exact(stopped_head_first input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(round_log_route s en(path_code _ _ (proj1 M:code (set_clock k s0)=guest_table) _ _ At)Inside)as(fin & u & Fin & Vu & Ven).
pose proof(more_reached 2 _ _ _ _(reached_trans _ _ _ _ _ _ At Fin))as LF.

pose proof(finish_ready_logs input ctxt s0(k+2)(more_clock 2 fin)(more_clock 2 u)D Heads1 Facts0 Clean0 U1 P1 Lv St LF (N.le_add_l _ _)
(more_reached 2 _ _ _ _ Vu))as Ready.
exact(merge_read_alive C u en Rate (path_mapped _ _ _ _ (M:mapped (set_clock k s0)) (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Fin Vu))) Ready Ven Hs).
Qed.
End Qcsc.

Module QdLo.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt.

Import QaOz QaMV.
Import Qal0.
Import Qbue QbJu.
Import QbBb.
Import Parameters SourceSemantics.
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import SourceSemantics Parameters.
Import QaUE Qik QMw Qanh QaCn QaDZ QaD0 QaD1 QS0 Qw7.
Import QaJ.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import HostMemory.
Import QFS QaZz Qjm QxX QIl QcZ QaHo Qa0X Qhr.
Import Qa8.

Import QAc Qhq QaGh QaRD Qwp.


Import Qfq.
Import QeB QfV QfN.
Import QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl QbY Qay.
Import Qbb Qfa QeG.
Import Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 QbR.
Import QcH QdF Qa3 Qdl QcF Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN.
Import QeI.
Import Qet Qcd Qd3 QdC Qe2 QaE.
Import Qbj Qcq QcO.
Import Qey Qgx QbH.
Import QbT Qbd QeM.
Import QbI Qfk Qb8.
Import Qrg.
Import Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw.
Import QazQ.
Import Qanh.
Import QaY4.
Import QbK Qbw QaD Qa2 Qaf.
Import Qa0E.
Import Qdq QaA Qp6 QGg QaJ QaR Qa1.
Import Qpq.
Import Q1V Qaut QqE Qg6 QbE.
Import Qai QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo Qak Qav.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qdb QaI Q4f Qft QKt QYl QadK QzS.
Import QxA QdR.
Import QzM.
Import Qa4u QHO.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qg1 QAb QsD Qo6 Qqb QaN QmN.
Import Qqo Qbbj QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QaVZ QCc Qak0 QZK QEE Qagn QbX QeD Qqp QadR Qai Qa41 Q2s Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z QaV Qay Qa9 QdL.
Import QbZA QbTG QbZB.
Import QN QT QG QQ Qdq Qbw QaJ Qb9 Qeb Qac QaD QU QZ.
Import QcF Qe7 Qfp Qgf QhE Qt1 QcO.
Import QcS Qe9 Qcr QaC QmU QmE QcE QeN.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import QjZ Qej QbH Qqk.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Import QdP Qe4.
Import Qba Qao QOL QEj Qbp Qaf QcP QqB Qcv Qbn Qfx.
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import QsG Q1Q.
Import Qg6 QI7 QgW Qcf.
Import Qar Qbe Qup.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 Qj3 QIE Qs3 Qd1.
Import Qgo.
Import QDC.
Import Qhj Qkq Qa2 QbT.
Import QhW QO5.
Import QaH QjJ Qja Q2f QbE.
Import Qa1C Qazt.
Import QaRA Qeg Qbi QeO.
Import Qbk Qmc.
Import Qdh Qam.
Import Qb8 Qa3 Qh4 QaNU QabF Qbae Quo Qf7 Qc6 Qvg Qny QZy.
Import Qcu Qacs QJE QbK.
Import QhG QK4 QLQ Qa5M QasJ QEP Q2l Qct.
Import Q1c.
Import QFH Q9Q Qfu Qoq.
Import Qcro Q4N QdG.
Import Qa4k Qbt QcR QbC Qyn Qag Qa4 Qp8 Qjw Qm1 Qbde Qah Qcm ProtectedGlobal.
Import QQj Qbf Qpw QmR Qdv QaO QaF QgT.
Import Qab QhH QdQ Qa0a QL6 QaM.
Import QcY.
Import QlX.
Import QJy QKa Qd0 Qyi QcG Qcs Qf4 QtW.
Import Qaq QaK Qnu Qad Qae Qi3 QbqJ QtK QJ Qaa Qc0 QaM6 QH6 QaG.
Import QaJD Qcrp QY.
Import QbA1 Qb6L Qbxl Qayo.
Import QaOA.

Import Qa9A.
Import Qi3 Qany.
Import QbAt.
Import QbZA QbTG QbZB Qbxl QbA1 QbEY.
Import Qaub Qayo QaVb.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt.

Import QaOz QaMV.
Import Qal0.

Import QbBb.
Import Qbue Qc6r QbJu QbZ1.

Import Qavq QbEX.
Import QbOg.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition log_mark (p:prog 64):option N:=match p with Seq (While _ (Seq (panLang.Call _ f _) _)) _=>if name_eqb f (strlit "log_append") then Some QbEY.scan_steps else None|_=>None end.
Definition log_selected p:bool:=match log_mark p with Some _=>true|None=>false end.
Lemma log_sites:QaV.guest_sites log_selected frame_iteration=[Seq log_while log_loop_tail].
Proof. vm_compute;reflexivity. Qed.
Definition merge_given:=List.app more_extras [(strlit "htab_union_into",Qcsb.scratch_union_price);List.last restore_given (strlit "state_restore",0)].
Definition merge_plan:=(strlit "incorporate_child_on_success",[top])::exit_plan.
Definition merge_exit T X P:=fold_marked lean_rate T X P log_mark 200 merge_plan (low_base T X P).
Definition merge_quote:=let T:=op_rows merge_given in let X:=op_loops in let P:=few_paid (op_rows more_extras) X in mwalk lean_rate T X P (merge_exit T X P) log_mark 200 [] frame_finish_select.
Definition merge_flat_of:=match merge_quote with Some n=>n|None=>0 end.
Definition merge_flat:=Eval vm_compute in merge_flat_of.
Print merge_flat.
Eval vm_compute in (QbEY.scan_steps,Qcsb.scratch_union_price,List.map (fun a=>(fst a,snd (snd a))) (List.firstn 5 (merge_exit (op_rows merge_given) op_loops (few_paid (op_rows more_extras) op_loops)))).
Lemma merge_checked:is_some merge_quote merge_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque evaluate guest_table guestAst source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk mwalk fold_live fold_marked op_rows op_loops fold_rates fold_alive grow.
Lemma log_mark_site a b n:log_mark (Seq a b)=Some n ->n=QbEY.scan_steps.
Proof. cbn [log_mark];intro Q;repeat match type of Q with context[match ?x with _=>_ end]=>destruct x end;first[discriminate Q|injection Q as <-;reflexivity]. Qed.
Section Alive.
Context {F:Type} (start:state 64 F).
Let root:=frame_iteration.
Hypothesis Cst:panSem.code start=guest_table.
Hypothesis Given:List.Forall (given_on root start) more_extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre few_pre).
Hypothesis Hot:paid_env witness_rate root start (QKP.rate_of hot_layers).
Hypothesis Logs:forall en,reached root start (Seq log_while log_loop_tail) en ->has_heap en ->alive_at lean_rate en log_while QbEY.scan_steps.
Lemma marks_hold a b n (s:state 64 F):log_mark (Seq a b)=Some n ->reached root start (Seq a b) s ->mapped s ->has_heap s ->alive_at lean_rate s a n.
Proof.
intros Q Re _ H.
assert(Sel:log_selected (Seq a b)=true) by(unfold log_selected;rewrite Q;reflexivity).
pose proof(QaV.reached_selected log_selected root start s (Seq a b) Cst Re Sel)as In.
unfold root in In;rewrite log_sites in In;destruct In as[Eq|[]].
rewrite(log_mark_site _ _ _ Q);rewrite<-Eq in Re.
assert(Ea:log_while=a) by exact(f_equal (fun p=>match p with Seq x _=>x|_=>p end) Eq).
rewrite<-Ea;exact(Logs s Re H).
Qed.
Lemma merge_exit_alive s:List.Forall (given_on root start) merge_given ->reached root start frame_finish_select s ->mapped s ->has_heap s ->alive_at lean_rate s frame_finish_select merge_flat.
Proof.
intros G Site M H;refine(mwalk_ok _ _ _ _ _ log_mark root start (op_rows_hold root start merge_given G) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) _ marks_hold 200%nat _ _ _ s (is_some_eq _ _ merge_checked) Site M H (knows_none F s)).
unfold merge_exit;apply fold_marked_ok;[exact(op_rows_hold root start merge_given G)|apply op_loops_hold|exact (few_paid_hold root start Given Pre Hot)|exact marks_hold|exact(low_base_hold root start Given Pre Hot merge_given G)].
Qed.
End Alive.
End QdLo.

Module QdLp.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX QaV Qft Qmy QG QU Qbn Qac QbE.
Open Scope N_scope.

Import Qaj Qnu Qcm Qah QaK.
Local Abbreviation root := incorporate_success_call.
Local Abbreviation union := (function_body guestFn_htab_union_into).
Import Q4Z.
Local Opaque guest_table evaluate.
Theorem destination_exists {F}(start en:state 64 F) parent :
code start=guest_table -> active_child start parent ->
reached root start union en -> exists dst, has_word en (strlit "dst") dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl & Parents & Closed & Sites & Check & Fn).
destruct(reached_incoming union_header (fun _=>false) named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)
as(site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:union_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(reached_selected _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ Code Check At)) Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller (gas_load(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller (child_gas_load 136))as[src|]eqn:S;[|discriminate].
injection Args as <-.
unfold gas_load in T;cbn[eval]in T;rewrite(gas_address_eval caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word (memory caller)(parent+n2w 136)%w)in T;injection T as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists (load_table(memory caller)parent 136);reflexivity.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIo Qqn Qaq QZ Qb5 QQ ProtectedGlobal Qah QeJ QeL QdO Qbp Qag QgS QdK QeT Qg9 Qqy Qkx QK5 QcM Qcm Qa9 Qan Qaa Qbt QbG QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qk9 Qcj.
Import Qel QIP QZU QeX QG.
Import Qmf Qvk Qbg.
Import Qr0 QLR QKd QBr QGB QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeO QaE QiL QY QaU ProtectedGlobal QIo Qqn Qan Qaw Qas Qb5 Qf1 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJO Q3G Q2L QG4 QaG Qft QPH QW8 QbE Q2k Q3H Q3I Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeJ Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXq Qaa Q1e QlX QjA QaM QXp Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhD Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcn Qbk QQ ProtectedGlobal Qad Qaa.
Import QeO Qfd.
Import Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdU Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdM.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpM RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnV Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm4 QlP HandlerFam3 Qnf QoE Qah QnP CoreSites2 Qon QoL Qkx Qm6 QlM QiG Qox Qov QeJ Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qod Qaj QhI Qez QhH Qbp QoJ QoH Qf3 Qog Qao Qag QnF QgR Qe5 QnU QoN Qc0 Qbz Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeE QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qki CoreSites3 QaT QaA Qnc Qbo Qdv QbG Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QbS Q20 QZc QRL QJm Qb5 QbG Qf1 Qkx QkK QdO QGB QW0 Q1U QIo Qqn Qab Qan Qbt QbC QqV Qbg.

Import QIw Q23 Q4i QZJ QZp Qvg QeL.
Import extra.
Import Q25 QZV.
Import Q1H Qkx Qi0 QGB Qmf.
Import QK5 Qnk QlM Qff.

Import Q4j QKz QHA QJm Qru QHO.


Import QI3 QMC Qa9 QxA QdR QzM Qdv QlX QjA Qny QsD Qnu QtN Qwe QY Qmy Qaq QaK Qan QdM QdU QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnP.
Import Ql0 Qcc QbV.
Import QLp QTX Qy7 QnV.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP Qbn QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 Qbh QBI Qa7 Qbv QaE.
Import QBQ Qwj Qzw QDi Qzm Qvq Qpg Qof Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa QaB QzG QcR QCh QB5 QCq Qht QAN Qrh.
Import QxG.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb QuF QFb QqG Qws.
Import QE7.
Import Qs3 QzD QsA Qj3 Qam.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import QAC Qtc QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos.
Import QGS QiX Qlw Qh4.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QvM QCM Qn8 Qdh.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM QiL.
Import Qr0 QLR QZn QKI QKd Qbt.
Import QdO QeX Qel QIP.
Import Qn5 Qbk.
Import Qf1 QAM Qwm QiD.
Import QWB Qaf.
Import Qiw Qg0 QdU QBr.
Import Qei.
Import Qb5 QbO Qc7 QhD QhP Qec QaS QaU Qbf Qac.


Import QaC Qau QaZ QaF QaO Qfi Qi3 QaW QaM QaI.
Import QgT Q2g Qo2 Qji QG1 Qpz.
Import QZ3 Ql7 Qgz QEI Q54 Qug QtN Qpw.
Import Q4P Qcs Qci.
Import QxA.
Import Q26.
Import QNG Q5Q Qjw Qpy.
Import SiteEm QnV Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm4 HandlerFam3 Qnf QoE QnP CoreSites2 Qon QoL Qkx Qm6 QlM QiG Qox Qov QeJ Qa4 Qax Qat Qbq QoV Ql1 Qlc Qod QhI Qez QhH Qbp QoJ QoH Qf3 Qog Qao Qag QnF QgR Qe5 QnU QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeE QdD Qa1 Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qki CoreSites3 QaT QaA Qnc Qbo Qdv QbG Qom QkK Qs9 Qte Qcj QlP Qk9 Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwR Qx1 LinDom LinRel Qxh Qes Qtu Qyv.
Import Q5D Quv.
Import QI3 QJO QlX QqX QU Qmy QaK QZ Qaq Qbz QY Qa9 Q6U QJ QQ QT QN Qaa Qab QbE QdT Qc0 QsD ProtectedGlobal.
Import QaG.
Import QRd QDD Qct.
Import Q6B Q7E.
Import Q6A QHO Qy7.
Import Q5T QAj Qny.
Import QbP Q4x Qnu QtK QKt.
Import Q8j QAb.
Import QDQ Qmt Qeg QgU QDn Qok Qrk QpI Qcu QaH.
Import Qkr.
Import QbX QaV Qck QbN Qb3.
Import Qtw.
Import Qan Qay Qa0 QcU QKi QeW QHI QbJ.
Import Qqo QKT Qf7 Qu9.
Import Qg1 Qe6 Qc5.
Import QAc QdK QeT Qdg QyL Qah Qcm.
Import QIm QxK QjA Qbs.
Import QtJ Qfb Qdk Qoa Qak Qav Qai.


Import QbS Qaj Qae.
Import Q1X QLH Qbg QbC QIB.
Import QDH Qad QW1 QYn Q8h Q5d Q8U.
Import QSE Q8V Qd6 QaY.
Import Q7U QqZ QTX Qc1.
Import Qait QEP QMx Q21 Qw8 QtT Qa4k QYl Q4Z QzS QabF QZy QHA Q4j Q5C Q5e Q8i QKD Q7F Q7S Q7D Q7T Q4y Q7G QC4 Qo6 Q0q Q2Q Qqb QFH Qaox Qce5.
Import QsS.
Import QbEk.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F) child parent prev:
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
active_child u parent ->has_word u(strlit "child")child ->
pair_packet u parent prev ->forall en,reached root u union en ->
exists dst keys nodes ord cap size stride, has_word en(strlit "dst")dst /\ cap<=4194304 /\ deletion_ready en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab & keys & nodes & ord & cap & size & stride & Htab & R & Order & Own & Rb & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp & Ptr & Limit).
rewrite <-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst & D).
destruct(deletion_destination u en parent dst(proj1 Mu)Act At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(refund_obligation2 u parent child Mu Act Ch Above Fr)
Own keys nodes ord cap size stride R Order caller Call)as(Field & Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(reached_success_cursor u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;split;[exact D|split;[|exact Re]].
destruct Order as (Base & Orders & Nodes & Keys & Tab).
change(2952790016<=w2n ord)in Base;lia.
Qed.
End QdLp.

Module Qc6s.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import QaGu Qa41 QaUA Q4Z Qi3 QbX Qay Qdb QaV Qh8 QaM QaI Q4f Qab QaC Qag QaG Qam Qaf Qaq QQ Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import Qa9 QzM Qdv QlX QY Qan QT QU.
Import Qa4u QHO QaK Qac QJ.
Import Qdc QtX QHq.

Import QI3 QjA Qnu Ql7 Qmy Qaj QN Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qak0 QZK QEE Qqo Qbbj Qbbk Qalf Qfu QeS QcW Qqp Qip Quc QgQ QiN QeD QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ Qai QbJ Qbf Qdm QdL.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import Qa9A QdLp Qb6O QbSP Qip Qbqw QcZ QtT.
Lemma exact_site {F}(iter site:state 64 F):
follows_route finish_edges frame_iteration iter finish_invocation site ->
exists ep, site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros (q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & q6 & s6 & [= <-] & E6 & q7 & last & [= <-] & E7 & _ & ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k (fin u en:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start 1 ->priced_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
unpaired_releases_from QG.entry_call start(0+1) ->saved_pair_words QG.entry_call start(0+1) ->
live_union_heads start ->stopped_union_heads start ->
reached QG.entry_call start Qc1.finish_body fin ->2<=clock fin ->reached Qc1.finish_body fin incorporate_success_call u ->
reached incorporate_success_call u(function_body guestFn_htab_union_into)en ->
exists dst keys nodes ord cap size stride, has_word en(strlit "dst")dst /\ cap<=4194304 /\ deletion_ready en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price (r & z & Top & Ztime) U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj1 M)as C.
destruct(finish_iteration_origin start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(buffer_prefix_reached head pre Prefix))as Loop.
destruct(frame_loop_enter pre On)as(w & G & Nz & Tick).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(route_reaches _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(path_clock_bound _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=guest_table)by exact(proj1 Mp).
assert(Hi:forall a,w2n heap_limit<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(timed_epilogue_high_at_prefix input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(finish_entry_cursor_key _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(finish_entry_current_key _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(done_word head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0 & rec0 & _ & Cur0 & Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(driver_record_floor input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo & Up).
destruct(reached_finish_kind start fin rec0 C Fin(eq_trans Kc Cur0))as(kd & Kd & Nk).
unfold gas_cell in Kd,Tag;rewrite Hi in Kd by(change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as <-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank & (_ & Full)).
pose proof Bank as Bank0.
destruct Bank as(child & rec & tail & root & stack & Ex & N & Ch & Lc & Pk & PB & fp & Fm & Buf).
pose proof(proj1 Ex)as(Ev & Cur & _).
pose proof(executing_stack_floor _ _ _ Ex)as Rlo.
pose proof(proj1(nested_frame_geometry _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo & FcHi & _);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:active_child fin child)by(unfold active_child;rewrite Ke;exact Ev).
destruct(reached_finish_kind start fin rec C Fin CurF)as(kd & Kd & Nk).
assert(KdP:gas_cell pre rec 16=panSem.Word kd).
{ unfold gas_cell in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by lia;lia. }
assert(K:gas_cell pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(bank_start_facts pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & _ & _ & _ & _ & _ & G0 & _ & Fp & Gp0 & Gp1 & Sc & _).
assert(Chain:current_chain pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:gas_cell fin rec 0=panSem.Word parent).
{ unfold gas_cell in G0|-*;rewrite Hi;[exact G0|change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by lia;lia]. }
pose proof(Q0q.finish_lexical fin u _ (proj1 Mf)Vu(proj1 Q0q.return_marks))as Lu.
destruct(merge_path_parent fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag & Kid & ActU & sn & m & v & ww & Psn & Fsn & Ks & Pre & Skip & Eq).

destruct(exact_site _ _ Route)as(ep0 & ->).
destruct(evaluate(Qc1.finish_body,fin))as[rr zz]eqn:Run.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev (path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia) Sc Gp1 ActU Kid (full_pair _ _ _(dispatch_packet_entry fin u parent prev Ready Lu)) en Ven).
Qed.
End Qc6s.

Module Qc6t.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qi3 Qdb QaM QaI Q4f Qab QaC Qag QaG Qam Qaq Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import QzM Qdv QlX.
Import Qa4u QHO QaK Qac.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqo Qbbj Qfu QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QaVZ QCc Qak0 QZK QEE Qagn QN QT QJ QbX QU QQ QY QeD Qqp QcG QadR QaF QaO Qai Qa41 Qaf Qaa Q2s Qbn Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z Qnu QaV Qay Qao Qa9 Qbf QdL.
Import Qany Qbt5 QbZD Qc6s Qcsb QcZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem scratch_inside_rounds:budget_inside frame_iteration(function_body guestFn_htab_union_into) scratch_union_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(covered_map _ _ _(covered_both _ _ covered_priced_heads(covered_both _ _ covered_setup(covered_both _ _ loop_head_storage(covered_both _ _ covered_facts covered_histories))))).
intros input ctxt s0 k (Price & D & Open & Facts & Meter & _) (result & last & Top & _ & Ztime) s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as Bs.
destruct(checked_pair_order (set_clock k s0) M Bs(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:driver_roots_from start(0+1))
by(intros q Late R;exact(payment_root_at_timed_exited input ctxt s0 k (0+1)D (setter_tables_next _ _ Setters)
(proj1(completed_authorizations_up start 0(0+1) ltac:(lia) Auth)) (Tr _ U1 P1) U1 P1 q ltac:(lia)R)).
assert(Roots2:driver_roots_from start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(creation_heads_from_receipt input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(finish_facts_next input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:live_union_heads start).
{ intros head pre Hd Px On Late Op.
pose proof(path_clock_bound _ _ _ _(QeD.buffer_prefix_reached head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:stopped_union_heads start).
{ intros head pre Hd Px On Late Dn;exact(stopped_head_first input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(round_union_route s en(path_code _ _ (proj1 M:code (set_clock k s0)=guest_table) _ _ At)Inside)as(fin & u & Fin & Vu & Ven).

pose proof(reached_trans _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qc1.finish_body,fin))as[rr zz]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(path_clock_bound _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(finish_union_count input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src & count & Src & Cell & Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1 (Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top (N.le_trans 2 3 _ ltac:(lia) Ztime)))) U1 P1 Lv St LF Late Vu Ven)as(dst & keys & nodes & ord & cap & size & stride & Dst & Origin & Ready).
exact(scratch_union_work en dst keys nodes ord cap size stride src count Men Dst Origin Ready Src Cell Small r t j Run Good Work).
Qed.
End Qc6t.

Module Qb7g.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGC QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.

Import Q44.
Import QU QaB Qc5 QLk QaZ Qaq5 QaK2.
Import QatZ QaLH QaJE.
Import Qavo.
Import Qav9 Qajp Qany.
Import QaQm QaPt QaLJ.
Import QaFj QaQn QaQo.


Import Qawz QaMV QaOz.
Import QaJF Qfr QxJ.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QbgO Qapi Qaua Qawa Qavq.
Import QaA0.
Import Qaub.
Import QaF3.

Import QaZ5.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Qv3 QW4.
Import Qae.
Import QbP.
Import QaLG.
Import QaIj.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QY8 QaM QaDi QdG.
Import QuS QFA QM1 QadQ QgF QrL.
Import QkS QaKg QaFh Q5H.
Import QaJD.
Import QdQ QcG QQ Qamt QXN.
Import QxJ Qv3 QauY QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa6.

Import Qaub Qayo.
Import QbgO.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.




Import Qanc QalZ Qaph.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qbbn QaRj Qa9I Qbbo QaJF.
Import QaVa QaIn.

Import QaF3 Qa7T Qawz QaIn.
Import Qa1l QaDD Qanb QamE Q5H Qanx QalY.
Import QMF Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.

Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import QaOA Qayo QaVb Qa5h.

Import QbiK.
Import QbeS.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaF QaO QN0 QgT QdG Qq1 QbO QE8 QmR QrG QhS QN QT QbB QfG Qt3.
Import QJ Q2s QIW QbV.
Import QuS QaqI QawZ Q5H Qamt QalY Qanx QamE Q37 Qanb Qarz QUj.
Import Qhm Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import QLk QG1 QQ QQX QxJ Qv3 QauY Qaa6 QXN QM1.
Import QaU QG9 Qbf Qfr Qac.
Import Q9D.
Import QbJt.

Import QaOz QaMV.
Import Qal0.
Import Qbue.
Import QbBb.

Import QbZ1 QbJu QdLo.

Import Qavq QbEX.
Import QbOg.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work walk awalk lwalk upper_map low_opcodes.
 
Definition merge_cleanup_price:=Eval vm_compute in 31+merge_flat.
Definition merge_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+merge_flat)).
Print merge_cleanup_price.
Print merge_done_exit.
Lemma rate_pays:QbA1.reserve_price<=lean_rate*16.
Proof. vm_compute;discriminate. Qed.
Lemma merge_from {F} (s:state 64 F):List.Forall (given_on frame_iteration s) more_extras ->
reached_budget frame_iteration s (function_body guestFn_htab_union_into) Qcsb.scratch_union_price ->
given_on frame_iteration s (List.last restore_given (strlit "state_restore",0)) ->List.Forall (given_on frame_iteration s) merge_given.
Proof.
intros Gm U Un;unfold merge_given;apply List.Forall_app;split;[exact Gm|constructor;[|constructor;[exact Un|constructor]]].
refine(given_one _ _ "htab_union_into" _ _ _ U);vm_compute;reflexivity.
Qed.
Section Premises.
Hypothesis Sm:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price.
Hypothesis Given:given_in_rounds round_given.
Theorem merge_cleanup_paid:QaIn.cleanup_bound lean_rate merge_cleanup_price.
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given done_pairs_hold) (covered_both _ _ Sm Qc6t.scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ (Qcsc.logs_alive_in_rounds lean_rate rate_pays) undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & Union) & E & Logs & Undo) s t j At Run M H (mid & u & n & L & _ & Eq & Exit & W & End & Fee).
specialize(G s At);pose proof(more_from s G (Site s At))as Gm.
assert(G4:List.Forall (given_on frame_iteration s) merge_given).
{ refine(merge_from s Gm (Union s At) _).
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(Hm:has_heap mid)by(change(has_heap(state_frame mid));rewrite Eq;exact H).
pose proof(proj1(merge_exit_alive s (proj1 M:panSem.code s=guest_table) Gm (pre_entry _ _ _ (few_precompile_paid _ _ G (Pair s t At Run))) (hot_inside _ _ _ At E) (Logs s At) mid G4 (reached_child _ _ _ _ _ _ (select_edge s) (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hm None u n Exit ltac:(discriminate) W eq_refl))as Bound.
change(room mid)with(room(state_frame mid))in Bound;rewrite Eq in Bound;change(room(state_frame s))with(room s)in Bound.
change(room t)with(room(state_frame t));rewrite End;change(room(state_frame u))with(room u).
change merge_cleanup_price with(31+merge_flat);lia.
Qed.
Theorem merge_finished_dear:Qawz.finished_rounds merge_done_exit.
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given done_pairs_hold) (covered_both _ _ Sm Qc6t.scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ (Qcsc.logs_alive_in_rounds lean_rate rate_pays) undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & Union) & E & Logs & Undo) s t At Run M H.
specialize(G s At);pose proof(more_from s G (Site s At))as Gm.
pose proof(pre_entry _ _ _ (few_precompile_paid _ _ G (Pair s t At Run)))as Pre;pose proof(hot_inside _ _ _ At E)as Hot.
assert(G4:List.Forall (given_on frame_iteration s) merge_given).
{ refine(merge_from s Gm (Union s At) _).
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(Parts:exists u v,evaluate(frame_step_select,before_selection s)=(None,u) /\evaluate(frame_finish_select,u)=(None,v)).
{ change(evaluate(Dec (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;change(eval s (panLang.Const(n2w 0)))with(Some(ValWord(n2w 0):panSem.v 64))in Run;cbv beta iota in Run.
destruct(bool_decide _)in Run;[|discriminate Run].
match type of Run with context[evaluate(_,?en)]=>change en with(before_selection s)in Run end.
destruct(evaluate(Seq frame_step_select frame_finish_select,before_selection s))as[o z]eqn:B;injection Run as -> _.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(frame_step_select,before_selection s))as[[o|] u]eqn:L;[discriminate B|exists u,z;split;[reflexivity|exact B]]. }
destruct Parts as(u0 & v0 & L0 & X0).
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+N.max(low_select_flat+5)(28+merge_flat)) eq_refl _).
refine(exclusive_sequence _ s low_select_flat merge_flat _ (proj1 M) M H (N.le_max_l _ _) (N.le_max_r _ _) _ _).
- exact(paid_none _ _ _ _ _ L0 (low_select_alive frame_iteration s Gm Pre Hot (before_selection s) (reached_child _ _ _ _ _ _ (select_edge s) (seq_left_run _ _ _)) M H)).
- intros u L Hu;rewrite L0 in L;injection L as <-.
exact(paid_none _ _ _ _ _ X0 (merge_exit_alive s (proj1 M:panSem.code s=guest_table) Gm Pre Hot (Logs s At) u0 G4 (reached_child _ _ _ _ _ _ (select_edge s) (seq_right_run _ _ _ _ L0)) (mapped_preserved _ _ _ _ L0 (M:mapped (before_selection s))) Hu)).
Qed.
End Premises.
End Qb7g.

Module QcIP.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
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
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.






Import Qanc QalZ Qaph.
Open Scope N_scope.
Import ListNotations.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Import Qavq Qa6A QaA0 Qawz Qc6g QaRj Qcgx Qc6h QaJF.
Import QbZW QaIn.



Definition small_round:=Eval vm_compute in N.max quick_price (139+Qcgw.storage_cheap).
Definition unit_fee:=Eval vm_compute in N.max ((Qb7e.read_fee+4)/5) (N.max ((Qb7g.merge_done_exit+97)/98-small_round) ((N.max Qb7g.merge_cleanup_price QbBb.low_quick_price+31)/32)).
Definition joint_frames_total:=Eval vm_compute in ledger_total small_round unit_fee revert_exit tx_credit (tx_credit+130).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid lean_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total).
Lemma expanded:given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>Qcr3.five_split QG.entry_call (set_clock k s0) lean_rate small_round).
Proof.
intro G;refine(covered_map _ _ _ (quick_given quick_price Qcgx.checked G)).
assert(Le:quick_price<=small_round)by(vm_compute;discriminate).
intros input ctxt s0 k Rows a b i Reach Map Has Run W;destruct(Rows a b i Reach Map Has Run W)as[H [K|K]];split;auto;left;lia.
Qed.
Theorem joint_frames:given_in_rounds round_given ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid lean_rate tx_body sys (function_body guestFn_run_frames) (ledger_total small_round unit_fee revert_exit tx_credit (tx_credit+130)))).
refine(hot_frames_from Qb7e.read_fee lean_rate small_round unit_fee revert_exit QbBb.low_quick_price Qb7g.merge_done_exit Qb7g.merge_cleanup_price _ _ _ (QbZ1.low_quick_given all_marked G) (Qb7g.merge_cleanup_paid all_marked G) _ _ (Qb7e.read_price all_marked G) _ (expanded G) (revert_dear all_marked G) (Qb7g.merge_finished_dear all_marked G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:covered_budget destroy_program destroy_given ->blob_price_fine ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(rounds_given_from(budget_within frame_iteration _ _ A)C)). Qed.




Print joint_frames_total.
Print unit_fee.
End QcIP.

Module Qcsd.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp4 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj Qdl QiS Qps Qb8 Qjb QaR Qcx Qne QaP Ql6 QnQ Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QcH Qak Qav QhL QcB Qe8 QgZ Qcg Qb4 Qao Qml Qab QaI Qdy QgV Qax QaY Qdk Qfb QeZ QaT9 QaUl QfY QcG Qbs QaO QaF Qac QgO Qai QbN Qhi Qag.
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
Import QN QT Qhm QG Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import Q07 QyH QdG QaF QQ QJ Qv3 QKP.

Import QaK1 QaRd QQX QUj Q4N QaDA QaDC QbNP QrX Qwz QDy QbV QJ QaqI QgF Q37.
Import QaXh QaTl Q2a Qvz Qsc Qbf Qacj Qal0 Qajp Qany QadR Qalf.
Open Scope N_scope.
Import Qaqr Qaww QUj Qcry QaLI QbN6 Qapi QQX QaDA.
Import QaUa QbA6.
Local Opaque evaluate guest_table guestAst evaluate_decls low_rate.
 

Import QaXo QaMd Q37 QM1 Qanb.
Definition grant_fee:N:=12084783354616.
Lemma grant_checked:given_price (normal_lookup grant_low) "recover_authority" grant_fee=true.
Proof. vm_compute;reflexivity. Qed.
Theorem grant_work F:@fine_budget F statement_steps (function_body guestFn_recover_authority) grant_fee.
Proof.
refine(env_price grant_low "recover_authority" _ _ _ ltac:(vm_compute;reflexivity) grant_checked).
unfold grant_low;apply sink_sound;[exact(sign_env F)|].
apply List.Forall_app;exact(conj(grant_rows_ok F)(sharp_rows_ok F)).
Qed.
Definition grant_map:=(auth_map marked_given) |+ (strlit "recover_authority",grant_fee).
Definition grant_flat:N:=3132472433735148822218.
Print grant_flat.
Lemma marked_checked:is_some(low_rate low_byte grant_map)grant_flat=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_at_rate C n:is_some(low_rate C grant_map)n=true ->signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid C QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) n).
Proof.
intros Q O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(function_body guestFn_set_delegation)s C grant_map _ n(is_some_eq _ _ Q)s(reached_root _ _)).
refine(QUj.put_given _ _ _ (strlit "recover_authority",grant_fee) (with_sign_ok _ _ _(upper_env(function_body guestFn_set_delegation)s marked_given Gm)) _).
refine(given_one _ _ "recover_authority" _ _ _ (everywhere_reached _ _ _ _ (grant_work _)));vm_compute;reflexivity.
Qed.
End Qcsd.

Module Qc6u.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition field_low:summary_map:=grant_low |+ (strlit "fn_mul",quick_field).
Lemma field_env F:@normal_env F (normal_lookup field_low).
Proof.
refine(put_name _ _ _ _ _).
- unfold grant_low;apply sink_sound;[exact(sign_env F)|apply List.Forall_app;exact(conj(grant_rows_ok F)(sharp_rows_ok F))].
- refine(named "fn_mul" (function_body guestFn_fn_mul) _ _ _);[vm_compute;reflexivity|exact(quick_field_work F)].
Qed.
Definition curve_low:=sink sharp_rows 300 field_low (strlit "secp256k1_recover").
Definition curve_fee:N:=Eval vm_compute in match normal_lookup curve_low(strlit "secp256k1_recover") with Some n=>n|None=>0 end.
Lemma curve_checked:given_price(normal_lookup curve_low) "secp256k1_recover" curve_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem curve_work F:@fine_budget F statement_steps (function_body guestFn_secp256k1_recover) curve_fee.
Proof.
refine(env_price curve_low "secp256k1_recover" _ _ _ ltac:(vm_compute;reflexivity) curve_checked).
unfold curve_low;apply sink_sound;[exact(field_env F)|exact(sharp_rows_ok F)].
Qed.
Print curve_fee.
Definition one_block:N:=sharp_steps 0.
Print one_block. Eval vm_compute in one_block.
Definition signer_fee:N:=Eval vm_compute in curve_fee+2*one_block+30000.
Print signer_fee.
Definition signer_specs:specs:=[(strlit "u256_is_zero",cost_only 200);(strlit "u256_lt",cost_only 200);(strlit "u256_gt",cost_only 300);
(strlit "heap_mark",cost_only 100);(strlit "alloc",cost_only 100);(strlit "heap_release",cost_only 100);
(strlit "rlp_put_u256",priced(fun _=>put_steps)(fun vs v=>written 1 41(dst_arg vs)v));
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with [_;_;panSem.Val(Word n)]=>string_steps(w2n n)|_=>0 end)string_put);
(strlit "rlp_encode_word",priced(fun _=>380)(fun vs v=>written 1 9(dst_arg vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128)(fun _=>word_in 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390)(fun vs v=>written 1 9(dst_arg vs)v));
(strlit "keccak256",priced sharp_price hashed_in);(strlit "secp256k1_recover",cost_only curve_fee);
(strlit "memcpy",priced(fun vs=>match vs with [_;_;panSem.Val(Word n)]=>copy_steps(w2n n)|_=>0 end)copied)].
Lemma signer_specs_ok F:@specs_ok F signer_specs.
Proof.
unfold signer_specs;apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 300 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply mark_spec|apply specs_cons;[apply alloc_spec|apply specs_cons;[apply release_spec|]]].
apply specs_cons;[apply put_u256_spec|apply specs_cons;[apply encode_bytes_spec|apply specs_cons;[apply encode_word_spec|]]].
apply specs_cons;[apply list_header_len_spec|apply specs_cons;[apply encode_list_header_spec|apply specs_cons;[apply keccak_spec|]]].
apply specs_cons;[eapply(cost_only_ok F _ _ _ _ _);[look_up|exact(curve_work F)]|].
apply specs_cons;[apply memcpy_spec|apply specs_nil].
Qed.
End Qc6u.

Module QdLq.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM1 QaqI QawZ Q5H Qamt QXN QalY Qanx QamE Q37 Qanb.
Import Qhm.
Import QaMd QFA Q76 QacG QatY.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkS QFq QuS QFA.
Import Q5g Qyj QdG QcG QyH Qux.
Import Qyi Qhx Qhg Qa1 Q3P Qjh QadB QJY.
Import QL2 QaiQ QacG Q76 QatY Q3D QaXo QaDD.
Import Qc6u.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Lemma short_hash x:x<136 ->sharp_steps x=one_block.
Proof. intro H;unfold one_block,sharp_steps;rewrite N.div_small by exact H;reflexivity. Qed.
Definition one_block_value:N:=48856.
Lemma one_block_eq:one_block=one_block_value. Proof. vm_compute;reflexivity. Qed.
Lemma cancel_start (b x y z:word 64):(b+x+y+z-b)%w=(x+y+z)%w.
Proof. rewrite <-!WORD_ADD_ASSOC,(WORD_ADD_COMM b),WORD_ADD_SUB;reflexivity. Qed.
Lemma low_sum (x y:word 64) A B:w2n x<=A ->w2n y<=B ->A+B<?wrap=true ->w2n(x+y)%w<=A+B.
Proof. intros X Y W;apply N.ltb_lt in W;rewrite sum_value;lia. Qed.
Lemma known_hash p out:sharp_price [p;panSem.Val(Word(n2w 64:word 64));out]=one_block_value.
Proof. unfold sharp_price;rewrite(short_hash(w2n(n2w 64:word 64))eq_refl);exact one_block_eq. Qed.
Lemma short_payload p (b x y z h:word 64) out:w2n x<=41 ->w2n y<=29 ->w2n z<=9 ->w2n h<=9 ->
sharp_price [p;panSem.Val(Word(b+x+y+z-b+(h+n2w 1))%w);out]=one_block_value.
Proof.
intros X Y Z T;rewrite cancel_start;unfold sharp_price.
pose proof(low_sum _ _ _ _ X Y eq_refl)as A;pose proof(low_sum _ _ _ _ A Z eq_refl)as B;pose proof(low_sum h(n2w 1)9 1 T(N.le_refl 1)eq_refl)as C;pose proof(low_sum _ _ _ _ B C eq_refl)as D.
rewrite(short_hash _(N.le_lt_trans _ _ 136 D eq_refl));exact one_block_eq.
Qed.
Local Opaque sharp_steps.


Theorem signer_work F:@fine_budget F statement_steps (function_body guestFn_recover_authority) signer_fee.
Proof.
refine(goes_budget F signer_specs 60 _ [strlit "auth"] _ (signer_specs_ok F) _).
intros vs w L;destruct vs as [|au [|? ?]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=signer_fee);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=signer_fee).
assert(Hx:forall k,k<=signer_fee ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=signer_fee ->kr v w' k) by(intros ? ? k H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=signer_fee) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_recover_authority,signer_specs;cbn [function_body body].
lwalk.
all:try solve[apply Hx;unfold after,signer_fee,put_steps in *;lia|apply Hr;unfold after,signer_fee,put_steps in *;lia].
all:repeat match goal with
|H:_<=string_steps(w2n(n2w 20)) |- _=>change(string_steps(w2n(n2w 20:word 64)))with 1200 in H
|H:_<=copy_steps(w2n(n2w 20)) |- _=>change(copy_steps(w2n(n2w 20:word 64)))with 700 in H
|H:written 1 41 _ _ |- _=>destruct H as (_ & _ & H)
|H:written 1 9 _ _ |- _=>destruct H as (_ & _ & H)
|H:word_in 1 9 _ |- _=>destruct H as (_ & H)
|H:string_put _ _ |- _=>destruct H as (_ & _ & _ & H & _);change(w2n(n2w 20:word 64)+9)with 29 in H
end.
all:repeat match goal with
|H:_<=sharp_price [_;panSem.Val(Word(n2w 64));_] |- _=>rewrite known_hash in H
|H:_<=sharp_price [_;panSem.Val(Word(?b+?x+?y+?z-?b+(?h+n2w 1))%w);_] |- _=>rewrite short_payload in H by assumption end.
all:try solve[apply Hx;unfold after,signer_fee,put_steps,one_block_value,curve_fee in *;lia|apply Hr;unfold after,signer_fee,put_steps,one_block_value,curve_fee in *;lia].

Qed.
End QdLq.

Module Qcse.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp4 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj Qdl QiS Qps Qb8 Qjb QaR Qcx Qne QaP Ql6 QnQ Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QcH Qak Qav QhL QcB Qe8 QgZ Qcg Qb4 Qao Qml Qab QaI Qdy QgV Qax QaY Qdk Qfb QeZ QaT9 QaUl QfY QcG Qbs QaO QaF Qac QgO Qai QbN Qhi Qag.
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
Import QN QT Qhm QG Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import Q07 QyH QdG QaF QQ QJ Qv3 QKP.

Import QaK1 QaRd Q4N QaDC QbNP QrX Qwz QDy QbV QJ QaqI QgF.
Import QaXh QaTl Q2a Qvz Qsc Qbf Qacj Qal0 Qajp Qany QadR Qalf.
Import Qaqr Qaww QUj Qcry QaLI QbN6 Qapi QQX QaDA.
Import QaUa QbA6.
Import QaXo QaMd Q37 QM1 Qanb.
Import Qc6u QdLq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls low_rate.
 
Definition signer_map:=(auth_map marked_given) |+ (strlit "recover_authority",signer_fee).
Local Transparent low_rate.
Definition signer_flat:N:=Eval vm_compute in match low_rate low_byte signer_map with Some n=>n|None=>0 end.
Local Opaque low_rate.
Print signer_flat.
Lemma marked_checked:is_some(low_rate low_byte signer_map)signer_flat=true.
Proof. vm_compute;reflexivity. Qed.
Theorem signer_at_rate C n:is_some(low_rate C signer_map)n=true ->signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid C QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) n).
Proof.
intros Q O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(function_body guestFn_set_delegation)s C signer_map _ n(is_some_eq _ _ Q)s(reached_root _ _)).
refine(QUj.put_given _ _ _ (strlit "recover_authority",signer_fee) (with_sign_ok _ _ _(upper_env(function_body guestFn_set_delegation)s marked_given Gm)) _).
refine(given_one _ _ "recover_authority" _ _ _ (everywhere_reached _ _ _ _ (signer_work _)));vm_compute;reflexivity.
Qed.
Theorem signer_delegation:signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid low_byte QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) signer_flat).
Proof. exact(signer_at_rate _ _ marked_checked). Qed.
End Qcse.

Module Qcsf.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV3 Qa5e QbY QbA QaYG.
Import HostMemory.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QrX Qsc Qvz QVW Qao Qaf QazH Qblo QbeM QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa2y QbA4 QbZF QbiI Qaic QxJ.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid tx_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at tx_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qcsf.

Module QdLr.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV3 Qa5e QbY QbA QaYG.
Import HostMemory.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QrX Qsc Qvz QVW Qao Qaf QazH Qblo QbeM QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa2y QbA4 Qc41 QcHQ Qaic QxJ.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid tx_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at tx_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdLr.

Module Qc6v.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4r Q6j Qzt Qbb Qbr QaV QG Qaf QJ QQ QT QN Qan Qaz Qav Qak QaH Qae Qhr Qa7 Qik Qanh QaJP QbX QOF Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import Q6j Qzt Qcd QLr Qbb Qbr QdV QaV Qdd Qah QG Qaf QJ QQ QT QN Qaz Qbv QfL Qav Qak QaH Qae Qev QxB Qhr Qrf Qik Qa7 QcN.
Import QbGX QbfB QMw Qa5D Qa60 Qao Qn2 QaPJ QbrY QaE QaR QaJ Qbfr QaD QY Qkj Qbd.
Import Qg4 QU Qaw Qawa QadR QaQ Qrh Qf4.

Import Qbn0 Qaiy Qalf Qc4O QxJ Qar Qht.
Theorem live_clear_price {F}(en:state 64 F) bs pl rows n bo arr tx log builder msg fence first outer src addr:
mapped en ->storage_key_order bs tx ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
count_live tx outer src en ->bounded_inners en src ->has_word en(strlit "addr")addr ->
Qf4.work_at en counted_destroy_body marked_price.
Proof.
intros Me Order Key (R & Reads & Floors & Links) (hp & H & Hi & _ & Ts & Slot & Row & Owned) Rows Addr.
refine(destroy_credit_work en Qalf.inner_limit _ _ Me _ eq_refl).
- intros u Visit.
refine(mark_ready en u bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) Me Visit _).

destruct(reached_incoming setter_header (fun _=>false) named_setter (proj1 setter_incoming_checked) (proj2 setter_incoming_checked)
counted_destroy_body en u (function_body guestFn_htab_set) (proj1 Me) eq_refl eq_refl Visit eq_refl)
as(site & caller & Prior & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
destruct(indexed_storage_clear_reached_call en caller site (strlit "htab_set")args bs pl rows n bo arr tx log builder msg fence first
Me R Reads Floors Order Key Links Prior Called eq_refl)as(Tables & _).
exact(runtime_message_tables_same_data caller (set_locals ls(dec_clock caller)) bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
- exists 0,hp;split;[exact H|lia].
- exists tx,(table_address outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
refine(linked_outer_values en hp outer _ _ eq_refl Row _).
refine(owned_terminal_mono _ _ _ _ _ _ Owned);intros v(r & In & <- & Width);exact(Rows r In Width).
Qed.
End Qc6v.

Module QdLs.
Import Qatk QbIe QbMJ QgL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaCL QkG QbvI QbvJ Qbsl Qbcf QbvK QVw Qjm Q0z Qas QY QT QMw QaJP QU Qbpk QpF QaE QQ Qa7 Qab QJ Qac Qag Qaa QN Qhr QG Qaz QaSP Qbv QaJ.
Import Qahp.
Import Qrf QtX.
Open Scope N_scope.

Import QAf QaVL QbkD QgL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.


Import Qbp Q1i QkG QaTJ QjH QaoZ Qa5Y Qjm QEU Q0z QajI QY QT Qzs Qa1S QU QpF QaE QQ Qa7 Qab QOF QJ QhW Qac Qag QdK Qay4 QaRI QaH QBQ QN Qar QG Qaz Qbv QaJ Qad Qgy QyN QaR Qw7.
Import Qahp.
Import Qrf QtX Qbpm.
Open Scope N_scope.


Import QdO Qa4 Qan Qao Qapy QbcF Qbbd Qaad Qatk Q4d Qas Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
 
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qa9D Qbn0 Qbn1 Qcpd QV5 QbYj Qaiy ReceiptHistoryRelocationStep Q0d Qaar Q5Y QAf Qzs QPp.
Import Qavp Qc6v.
Section Steps.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Lemma settlement_relocate (s t:S):history_relocation_step log s t bs tx msg fence first ->iterator_move low s t bs tx msg fence first.
Proof.
intros R;destruct Layout as(_ & _ & _ & LT & _).
exact(count_iterator_relocation s t low bs tx msg fence first log ltac:(lia) High R).
Qed.
Lemma settlement_data (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros A B C (Live & Inner);split;[exact(count_live_data s t _ _ _ A B C Live)|].
exact(reserve_move s t low bs tx msg fence first src(settlement_relocate s t(history_relocation_data log s t bs tx msg fence first A B C))Inner).
Qed.
Theorem commit_live (en:S)ca:
mapped en ->has_word en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->
forall e,reached commit en clear_storage e ->Pk e /\L e.
Proof.
intros Map Addr CK Initial Live.
pose proof(proj1 Map)as Code.
pose proof Layout as(Order & _ & Before & After & _).
set(builder:=BuilderKeyBuffer buf).
set(P:=fun x:S=>Pk x /\Key x ca /\L x).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D B C (Q & K & I).
exact(conj(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first u v D B C Q)
(conj(packet_key_keep bs tx log msg fence first u v ca(history_relocation_data log u v bs tx msg fence first D B C)K)
(settlement_data u v D B C I))). }
assert(Leaves:forall a f xs x b ls rt o v,commit_leaf f=true ->reached commit en a x ->calls_here a f xs ->
QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(b,call)=(o,v) ->finish_or_error o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(entry_reached _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
destruct Inv as(Q & Read & I).
pose proof Q as((Tables & Indexes & Ordered & Linked) & _ & (J & C & K) & _).
assert(End:Pk v /\history_relocation_step log u v bs tx msg fence first /\iterator_directory_step u v tx).
{ unfold commit_leaf in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qdb.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(write_finish(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value & ->);rename Eval0 into Eval.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & key & val & _ & Link & T & E & V).
pose proof(modify_state_commit_journal_key en u ca Code Addr Visit)as Eq.
change(has_word u(strlit "key")ca)in Eq;unfold has_word in E,Eq;rewrite Eq in E;injection E as <-.
destruct(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v ca val value
(path_mapped _ _ _ _ Map Visit) Q Read (ex_intro _ tab(conj Link T)) Eq V Eval)as(N & Move).
exact(conj N(conj Move(count_iterator_jset en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Eval))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qdb.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(write_finish(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value & ->);rename Eval0 into Eval.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(packet_destroy O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v value Mu Q Eval)as(N & Move).
exact(conj N(conj Move(count_iterator_destroy u v bs pl rows n bo arr tx log builder msg fence first value Mu Tables Indexes Ordered Linked Order K Before After J C Eval))). }
destruct End as(N & Move & Dir).
exact(conj N(conj(packet_key_keep bs tx log msg fence first u v ca Move Read)
(directory_advance O ws item bs pl rows n bo arr tx log buf msg fence first u v low outer src N Dir(settlement_relocate _ _ Move)I))). }
intros e To.
assert(Pe:P en)by exact(conj Initial(conj CK Live)).
destruct(tree_site_called site_body site_table site_loops commit en P 0(fun _=>false)commit_leaf Map(fun u v _=>Same u v)
(fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))
as[Done|[(a & x & Bad & _)|(a & x & f & xs & b & ls & rt & Leaf & Ax & Here & Enter & _ & Px & In)]];[exact(conj(proj1 Done)(proj2(proj2 Done))) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold commit_leaf in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qdb.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(jset_entry_only(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_ & ->).
exact(conj(proj1 Px)(proj2(proj2 Px))).
- pose proof(Qdb.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(destroy_entry_only(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_ & ->).
exact(conj(proj1 Px)(proj2(proj2 Px))).
Qed.

Theorem commit_live_price (en:S)ca:
mapped en ->has_word en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->
cheap_destroys commit en.
Proof.
intros M A K Q Live e R.
destruct(commit_destroy_address en e (proj1 M) R)as(addr & Arg).
destruct(commit_live en ca M A K Q Live e R)as((Idx & _ & (_ & _ & Sk) & _) & Dir & Bound & _).
exact(live_clear_price e bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first outer src addr (path_mapped _ _ _ _ M R) (proj1 Layout) Sk Idx Dir Bound Arg).
Qed.
End Steps.
End QdLs.

Module QdLt.
Import Qaqn QaGo QTR QgL QaoZ.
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
Import Qk6 QjH Qatx Qatk QWh Qahp Qave QauR Qu2 QR4 Qjm QxX Qdc QTY QEY QfL Qas QT Qym QU QalT Qap QaU Qak QIl QQ QcZ Qto Qp6 Qab Qai QJ Qde Qac Qag Qaqm Qatz Qv9 Qsq QGx Qpq Qaa QN Qam Qhr QG Qaz.
Import QaDv Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwt Qbr QaV Qaf.
Open Scope N_scope.
Import QH2 QzE Qar.
Import QJ QFK QGe QeL QdO Qapy Qaad Qawx QPp.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbG Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qei QaBv QayP QaPE QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Qajq Qblr Qa9D QbiG Q0d Q3C Qa5 Qde Qi4.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qavp QdLs.
Section Setter.
Variables(T:prog 64)(reach:list funname).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qay.excludes_site destroy_mark(no_destroy reach)body=true.
Hypothesis site_table:forallb(Qay.excluded_entry other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qay.excludes_site other_commit(in_list reach)body=true.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem paid_writer input ctxt s0 k caller (s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start message_continuation caller ->witness_cache_after_workspaces start ws ->
at_prefix start caller body s ->mapped s ->has_word s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys body s.
Proof.
intros D start U P Rc Work Base M Addr Amount Init.
assert(Read:forall g z val,reached body s getter g ->state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(prefix_inside start caller body s getter g Base V)as(A & Site).
exact(paid_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val
D U P Rc Work A Site (path_mapped _ _ _ _ M V) Arg
(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init) Get). }
refine(cheap_through [strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qdb.entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qay.excluded_reach _ _ site_table body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2: destruct Case as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh0 & Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in *.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:has_word u(strlit "addr")ca).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn [extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(path_code _ _ (proj1 M) _ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca
(Read g z val Visit E Arg Get) Fresh Frame)as(Q & K & Live).
exact(commit_live_price O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u ca (path_mapped _ _ _ _ M At) A K Q Live).
Qed.
End Setter.
End QdLt.

Module QcIQ.
Import Qaqn QaGo QTR QgL QaoZ.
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
Import Qk6 QjH Qatx Qatk QWh Qahp Qave QauR Qu2 QR4 Qjm QxX Qdc QTY QEY QfL Qas QT Qym QU QalT Qap QaU Qak QIl QQ QcZ Qto Qp6 Qab Qai QJ Qde Qac Qag Qaqm Qatz Qv9 Qsq QGx Qpq Qaa QN Qam Qhr QG Qaz.
Import QaDv Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwt Qbr QaV Qaf.
Open Scope N_scope.
Import QH2 QzE Qar.
Import QJ QFK QGe QeL QdO Qapy Qaad Qawx QPp.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbG Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qei QaBv QayP QaPE QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Qajq Qblr Qa9D QbiG Q0d Q3C Qa5 Qde Qi4.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbJe QaQl Qbn1 Qbn0 Qa5f Q5Y.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Definition wipe:prog 64:=panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")].
Lemma erase_eq:erase=Seq wipe(writer_body cleared_rest).
Proof. reflexivity. Qed.
Import Qavp Qc6v QdLt.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Theorem paid_credit input ctxt s0 k caller (s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start message_continuation caller ->witness_cache_after_workspaces start ws ->
at_prefix start caller credit s ->mapped s ->has_word s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys credit s.
Proof.
destruct create_through as(A & B & C & E).
exact(paid_writer create_rest account_reach create_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca).
Qed.
Lemma paid_wipe s ca:mapped s ->Pay ca s ->cheap_destroys wipe s.
Proof.
intros M Pay0 e R.
destruct(reached_step _ _ _ _ R)as[[E _]|(p & t & E & Next)];[discriminate E|].
unfold wipe in E;inversion E;subst.
destruct(destroy_binds s _ p ls rt(proj1 M)H5)as(-> & addr & A).
set(u:=set_locals ls(dec_clock s))in *.
destruct(destroy_entry_only u (function_body guestFn_destroy_storage)e (proj1 M)Next ltac:(vm_compute;reflexivity))as(_ & ->).
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as((Idx & _ & (_ & _ & Sk) & _) & _ & L0 & B & _).
exact(live_clear_price u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first outer src addr M (proj1 Layout) Sk Idx L0 B A).
Qed.
Theorem paid_erase input ctxt s0 k caller (s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start message_continuation caller ->witness_cache_after_workspaces start ws ->
at_prefix start caller erase s ->mapped s ->has_word s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys erase s.
Proof.
intros D start U P Rc Work Base M Addr Amount Pay0 e R.
rewrite erase_eq in Base,R.
destruct(step_seq wipe (writer_body cleared_rest)s destroy_mark (function_body guestFn_destroy_storage) e eq_refl eq_refl R)as[Inside|(m & Run & Later)].
{ exact(paid_wipe s ca M Pay0 e Inside). }
destruct(plain_call_exit _ _ s None m Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
destruct(destroy_binds s _ b ls rt(proj1 M)En)as(-> & _).
set(u:=set_locals ls(dec_clock s))in *.
assert(V:reached (Seq wipe(writer_body cleared_rest))s (function_body guestFn_destroy_storage)u).
{ eapply reached_child;[eapply reached_child;[constructor|apply seq_left_run]|apply called_run with(rt:=rt);exact En]. }
pose proof(reached_trans _ _ _ _ _ _ (proj2 Base)V)as Site.
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(Q & K & Live).
destruct(packet_destroy O ws item bs pl rows n bo arr tx log buf msg fence first Layout u t v M Q Ev)as(N & Move).
pose proof(helper_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u t _ v low outer src
D U P Site M Q (or_introl eq_refl) ltac:(intros H;contradiction H;reflexivity) Ev N Low High Move Live)as Lt.
set(z:=set_locals(locals s)t)in *.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t z ca eq_refl
(conj N(conj(packet_key_keep bs tx log msg fence first u t ca Move K)Lt)))as PayZ.
assert(Z:reached (Seq wipe(writer_body cleared_rest))s (writer_body cleared_rest)z).
{ eapply reached_child;[constructor|apply seq_right_run;exact Run]. }
pose proof(prefix_inside start caller _ _ _ _ Base Z)as Bz.
destruct cleared_through as(A & B & C & E).
refine(paid_writer cleared_rest account_reach cleared_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller z ca D U P Rc Work Bz (path_mapped _ _ _ _ M Z) Addr _ PayZ e Later).
exact(conj(proj1 Amount)(conj(proj1(proj2 Amount))(code_hash_word input ctxt s0 k _ z D(proj2 Bz)))).
Qed.
End Charges.
End QcIQ.

Module QcIR.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qao Qbo Qan QLX Qgh QgV Qcx QbR Qga Qbq Qbc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QFl QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QwE QUm QNW Qqq QaL QlU Qcl.
 
Import Qa9D Qcra Qblr QbiG QbNW QbJg QbZo Q8q QaQl Qajq Qkj QdO Qde Qav QbI6.

Import SourceSemantics.
Import QcHq QcfN Qaek Q5f.
Import Q2S Qc4a Qc4b Qc4c QbJf QbEG Qc4d QlQ QdR Qbls QauX QPp.
Import Qa9z Qme.
Import Qavp QcIQ.
Section Clear.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis Pairs:saved_pair_words QG.entry_call start 0.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Let Ends:=fun p s r t (_:reached QG.entry_call start p s) (_:evaluate(p,s)=(r,t))=>N.le_0_l (clock t).
Local Abbreviation Query:=(Qa9z.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(Qa9z.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Ends).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Local Abbreviation R:=(row_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation I:=(scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation Mc:=(path_mapped _ _ _ _ M0 Root).
Import QaB QaoL Qa9.
Local Abbreviation Scan:=(proj1(proj2(proj2(proj2(proj2 Storage))))).
Lemma clear_both p u f args b ls rt:clear_effect f args=true ->calls_here p f args -> reached receipt_prefix caller p u ->
R u -> L u -> QJ.entry_call u f args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock u)) /\
forall v t,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof.
intros Good Here At Inv Live Enter.
destruct(clear_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W del p u f args b ls rt Good At Inv Enter)as(Q & key & K & Addr).
unfold clear_effect in Good;apply andb_true_iff in Good as(G & _);apply bool_decide_spec in G;subst f.
pose proof(path_mapped _ _ _ _ Mc At)as M.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as A.
pose proof(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins tx_merge_marker message_continuation caller p u _ args b ls rt At Here Enter))as Site.
destruct(settlement_shape input ctxt s0 k true u args b ls rt D(proj1 M)Enter Site)as(-> & Shape).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u en key eq_refl(conj Q(conj K Live)))as Ini.
split.
- exact(paid_erase O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key D U Pairs Root World(conj A Site)M Addr Shape Ini).
- intros v t Run.
destruct(paid_erase_return O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key t v D U Pairs Root World(conj A Site)M Addr Shape Ini Run)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals u)t)eq_refl eq_refl eq_refl L0).
Qed.
Lemma item_live p u b ls rt v z:reached receipt_prefix caller p u -> L u ->
QJ.entry_call u(strlit "htab_item")item_args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->L(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros At Live (vs & A & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ Mc At)as M;rewrite(proj1 M)in Look.
pose proof(receipt_read_env(strlit "htab_item")eq_refl vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u (set_var(strlit "s")v(set_locals(locals u)z))Data Dt Bt Live).
Qed.
Definition at_row s:=R s /\ L s.
Lemma row_full_keeps p u f args b ls rt v t:clear_effect f args=true ->calls_here p f args -> reached receipt_prefix caller p u ->
at_row u -> QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->at_row(set_locals(locals u)t).
Proof.
intros Good Here At (Inv & Live) Enter Run;split.
- exact(clear_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W del Writers p u f args b ls rt v t Good Here At Inv Enter Run).
- exact(proj2(clear_both p u f args b ls rt Good Here At Inv Live Enter)v t Run).
Qed.
Definition in_scan s:=I s /\ L s.
Lemma step_live p s t:del<>n2w 0 ->scan_step p=true ->reached receipt_prefix caller p s ->in_scan s ->evaluate(p,s)=(None,t) ->in_scan t.
Proof.
intros Nz Step At (Inv & Live) Run;split.
- exact(step_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan p s t Nz Step At Inv Run).
- destruct(step_shape p Step)as(sh & q & -> & Keep & _).
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qme.normal_bind_clock _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")item_args b ls rt)as Enter.
assert(Types:shape_of v=sh /\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_ && _)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1 & S2).
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(item_live _ s b ls rt v z At Live Enter Call)as Lv.
assert(Final:at_row u).
{ refine(keeps_sound[strlit "del";strlit "s"]no_prog clear_effect receipt_prefix caller at_row _ _ row_full_keeps q Keep _ u Next (conj Row Lv) Tail).
- intros x y G M Be Lo (Ix & Lx);split.
+ exact(row_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del x y G M Be Lo Ix).
+ exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x y G M Be Lx).
- intros p0 x y Bad;discriminate Bad. }
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u (leave_local s u(strlit "s"))eq_refl eq_refl eq_refl(proj2 Final)).
Qed.
Definition after_item:=match deletion_row with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition has_item:=match after_item with Seq(If g _ _) _=>g|_=>panLang.Const(n2w 0)end.
Definition inc_i:=match after_item with Seq _ (Assign Local _ e)=>e|_=>panLang.Const(n2w 0)end.
Definition erase_args:=[RField 1(Var Local(strlit "s"))]:list(exp 64).
Lemma clear_at_row s q x args b ls rt:del<>n2w 0 -> reached receipt_prefix caller deletion_row s -> in_scan s ->
lreach deletion_row s q x -> calls_here q(settlement_name true)args -> QJ.entry_call x(settlement_name true)args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Nz At (Inv & Live) Lex Here En.
change deletion_row with (DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")item_args after_item)in At,Lex.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lex)as[(-> & _)|(body & ls0 & rt0 & val & z & Enter & Run & Sh & Ty & Rest)].
{ destruct Here as(Bad & _);discriminate Bad. }
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ body ls0 rt0 val z Nz At Inv Enter Run)as Row.
pose proof(item_live _ s body ls0 rt0 val z At Live Enter Run)as Lv.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Run Sh Ty))as Nx.
change after_item with (Seq(If has_item (panLang.Call(Some(None,None))(settlement_name true)erase_args)panLang.Skip)(Assign Local(strlit "i")inc_i))in Nx,Rest.
destruct(QauX.lreach_seq _ _ _ _ _ _ _ Rest Here)as[If0|(y & _ & Ass)].
2:{ pose proof(lreach_leaf (Assign Local(strlit "i")inc_i) y q x (fun r w H=>ltac:(inversion H))Ass)as E;subst q;contradiction. }
destruct(lreach_if _ _ _ _ _ _ If0)as[(-> & _)|(g & G & Arm)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ Nx(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ G))as Ab.
destruct(negb(bool_decide(g=n2w 0)))eqn:Test.
2:{ pose proof(lreach_leaf panLang.Skip _ q x (fun r w H=>ltac:(inversion H))Arm)as E;subst q;contradiction. }
destruct(lreach_plain2 _ _ _ _ _ _ Arm)as(-> & ->).
destruct Here as(_ & <-).
exact(proj1(clear_both (panLang.Call(Some(None,None))(settlement_name true)erase_args) _ (settlement_name true) erase_args b ls rt eq_refl (conj eq_refl eq_refl) Ab Row Lv En)).
Qed.
Theorem scan_price (Older:forall b len,W b len -> w2n b+len<=w2n tx) (Live:L caller)
q x args b ls rt:lreach message_continuation caller q x -> calls_here q(settlement_name true)args ->
QJ.entry_call x(settlement_name true)args b ls rt -> cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Lex Here En.
destruct(clear_origin caller x q args Lex Here)as(u & At & Visit).
destruct(region_origin caller u Mc At)as(w & v & Path & Read & _ & -> & g & Guard & On).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Aw;pose proof(path_mapped _ _ _ _ Mc Aw)as Mw.
destruct(scan_reached O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Storage P Ends w Aw)as(C & Out).
pose proof Storage as(_ & _ & _ & _ & (Oc & Od & Sd & Rows) & _).
pose proof(proj2(proj2(proj1 C)))as Sy.
assert(V:v=ValWord del).
{ refine(loaded_word w _ v(out+n2w 24)%w del Read _ _).
- unfold has_word in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst v.
assert(Dl:has_word(set_var(strlit "del")(ValWord del)w)(strlit "del")del)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Nz:del<>n2w 0).
{ intro E;apply On;unfold scan_guard in Guard;cbn[eval]in Guard;unfold has_word in Dl;rewrite Dl,E in Guard.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Guard;injection Guard as <-;reflexivity. }
set(c:=set_var(strlit "del")(ValWord del)w)in *.
assert(Ic:in_scan c).
{ split.
- split;[split;[exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))|exact(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0))]|exact Dl].
- refine(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High w c eq_refl eq_refl eq_refl _).
exact(live_at_scan O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller D U Pairs Root World be0 rcs skey fee j (proj1(proj2(proj2 Storage)))
(early_free O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)
(fun a len H=>Older a len(or_introl H))(proj1 Storage) raw rd stb sd rn rc sn sc out del w Storage Older P Live Aw). }
rewrite scan_shape in Aw.
pose proof(reached_child _ _ _ _ _ _ Aw(dec_run(strlit "del")One deleted_read(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Ac.
pose proof(reached_child _ _ _ _ _ _ Ac(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ Guard))as Ab.
destruct(bool_decide(g=n2w 0))eqn:G;[apply bool_decide_spec in G;contradiction|].
change(reached receipt_prefix caller scan_body c)in Ab.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k [strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->in_scan s ->in_scan t).
{ intros s t H M Be Lo (Is & Ls);split.
- exact(scan_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del s t H M Be Lo Is).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t H M Be Ls). }
destruct(clear_loop_site caller in_scan Same (fun s t=>step_live deletion_row s t Nz eq_refl)c q x args Ab Ic Visit Here)as(z & Az & Iz & Row).
exact(clear_at_row z q x args b ls rt Nz Az Iz Row Here En).
Qed.
End Clear.
End QcIR.

Module QcIS.
Import Qaqn QaGo QTR QgL QaoZ.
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
Import Qk6 QjH Qatx Qatk QWh Qahp Qave QauR Qu2 QR4 Qjm QxX Qdc QTY QEY QfL Qas QT Qym QU QalT Qap QaU Qak QIl QQ QcZ Qto Qp6 Qab Qai QJ Qde Qac Qag Qaqm Qatz Qv9 Qsq QGx Qpq Qaa QN Qam Qhr QG Qaz.
Import QaDv Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwt Qbr QaV Qaf.
Open Scope N_scope.
Import QH2 QzE Qar.
Import QJ QFK QGe QeL QdO Qapy Qaad Qawx QPp.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbG Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qei QaBv QayP QaPE QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Qajq Qblr Qa9D QbiG Q0d Q3C Qa5 Qde Qi4.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbJe QaQl Qbn1 Qbn0 Qa5f Q5Y.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Import Q8q Q75 Qb6E QbNW QbJg QbJf QXi QW3 Qa9 Qaek QaaM Qaa4 QbEG Qbls Q36.
Import lemmas.

Import Qan Q9n QbU Qap QJX Qag.
Import Qav.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list (stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start message_continuation caller.
Hypothesis Work:witness_cache_after_workspaces start ws.
Variables (be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv (u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached receipt_prefix caller q x ->lreach message_continuation caller q x ->CreditInv x ->
calls_here q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\at_prefix start caller credit en /\mapped en /\amount_shaped en /\
exists key,has_word en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex (Inv & Live) Here Good En u.
destruct(Q8q.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x (strlit "create_ether") args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex))Here En)as At.
pose proof(path_code _ _ (proj1 mapped0) _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex)))as C.
destruct(settlement_shape input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma credit_first (x y:S):reached receipt_prefix caller sender_credit x ->lreach message_continuation caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QJX.sender_operand;credit_amount "gra"]).
destruct(plain_call_exit (strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:calls_here sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout (proj1 Work) start caller mapped0 (declaration_base _ _ _ D) Rc Scratch
(fun u a rv w R Qu Au Ku E=>packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E (N.le_0_l _) Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x (strlit "create_ether") args credit ls rt v t eq_refl Here A (proj1 Inv) En Ev).
- pose proof(paid_return create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High credit_returns_commit input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach message_continuation caller q x ->
calls_here q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc (I & J);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args (path_code _ _ (proj1 mapped0) _ _ Rc)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live) Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE.
Import QaFi.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Import words.
Import Qhb Qa1k.
Import Qblp Qblq QaRi QbeN Qa6z Qco.
Import finite_map.
Import Q36 QaQ Qbbi Qblk Qa5 QU.
Import QbTv Qa2s QaG3 QqC QY Qac.
Import words.

Import QcfV Qaqr QbZn Qa7.
Import Qcrb QbZo.
Import Qavp QcIR Qbls QcfU QbEG Qcq8 Qauq QaCv.
Definition ready_work clear:=covered_starts(fun _ _ s0 k=>
forall caller,reached QG.entry_call (set_clock k s0)message_continuation caller ->
settlement_ready(set_clock k s0)caller ->
forall q x args b ls rt,lreach message_continuation caller q x ->
calls_here q(settlement_name clear)args ->QJ.entry_call x(settlement_name clear)args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x))).
Theorem clear_ready_work:ready_work true.
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & Facts) caller Rc
(out & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & outer & src & Addr &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out0 & del &
Work & Layout & Storage & Q & _ & Older) & Top & Own & Live) q x args b ls rt Lex Here En.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
pose proof(proj2(proj1 Layout))as High.
exact(scan_price O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out0 del
input ctxt s0 k caller D M B Rc U P Work Layout Storage Q (w2n out+96) outer src
ltac:(lia) ltac:(lia) Older Live q x args b ls rt Lex Here En).
Qed.

Theorem live_writer:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) tx_body en ->
forall q e args b ls rt,lreach tx_body en q e ->calls_here q(settlement_name true)args ->
QJ.entry_call e(settlement_name true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(covered_map _ _ _ (covered_both _ _ joint_returns(covered_more 13 _ clear_ready_work))).
intros input ctxt s0 k (Joint & W) en R q e args b ls rt L H E.
destruct(settlement_origin true en e q args L H)as(site & body & ps & sh & val & u & Path & Call & Run & Sh & Shape & Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)message_continuation caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W (more_clock 13 caller)(more_reached 13 _ _ _ _ Rc)(raise_ready _ _ (Joint caller Rc))
q (raised 13 e)args b ls rt(lreach_more 13 _ _ _ _ Tail)H(raised_call 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs & _ & _ & Tick);rewrite(raised_entry 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step (raised 13 y)(raised_reached 13 _ _ _ _ Ry)r(raised 13 t)n(raised_run 13 _ _ _ _ Ev N)N _).
rewrite raised_work;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End QcIS.

Module Qc6w.
Import Qaqn QaGo QTR QgL QaoZ.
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
Import Qk6 QjH Qatx Qatk QWh Qahp Qave QauR Qu2 QR4 Qjm QxX Qdc QTY QEY QfL Qas QT Qym QU QalT Qap QaU Qak QIl QQ QcZ Qto Qp6 Qab Qai QJ Qde Qac Qag Qaqm Qatz Qv9 Qsq QGx Qpq Qaa QN Qam Qhr QG Qaz.
Import QaDv Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwt Qbr QaV Qaf.
Open Scope N_scope.
Import QH2 QzE Qar.
Import QJ QFK QGe QeL QdO Qapy Qaad Qawx QPp.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbG Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qei QaBv QayP QaPE QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Qajq Qblr Qa9D QbiG Q0d Q3C Qa5 Qde Qi4.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbJe QaQl Qbn1 Qbn0 Qa5f Q5Y.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Import Q8q Q75 Qb6E QbNW QbJg QbJf QXi QW3 Qa9 Qaek QaaM Qaa4 QbEG Qbls Q36.
Import lemmas.

Import Qan Q9n QbU Qap QJX Qag.
Import Qav.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list (stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start message_continuation caller.
Hypothesis Work:witness_cache_after_workspaces start ws.
Variables (be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv (u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached receipt_prefix caller q x ->lreach message_continuation caller q x ->CreditInv x ->
calls_here q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\at_prefix start caller credit en /\mapped en /\amount_shaped en /\
exists key,has_word en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex (Inv & Live) Here Good En u.
destruct(Q8q.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x (strlit "create_ether") args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex))Here En)as At.
pose proof(path_code _ _ (proj1 mapped0) _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex)))as C.
destruct(settlement_shape input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma credit_first (x y:S):reached receipt_prefix caller sender_credit x ->lreach message_continuation caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QJX.sender_operand;credit_amount "gra"]).
destruct(plain_call_exit (strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:calls_here sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout (proj1 Work) start caller mapped0 (declaration_base _ _ _ D) Rc Scratch
(fun u a rv w R Qu Au Ku E=>packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E (N.le_0_l _) Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x (strlit "create_ether") args credit ls rt v t eq_refl Here A (proj1 Inv) En Ev).
- pose proof(paid_return create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High credit_returns_commit input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach message_continuation caller q x ->
calls_here q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc (I & J);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args (path_code _ _ (proj1 mapped0) _ _ Rc)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live) Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE.
Import QaFi.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Import words.
Import Qhb Qa1k.
Import Qblp Qblq QaRi QbeN Qa6z Qco.
Import finite_map.
Import Q36 QaQ Qbbi Qblk Qa5 QU.
Import QbTv Qa2s QaG3 QqC QY Qac.
Import words.

Import QcfV Qaqr QbZn Qa7.
Import Qcrb QbZo.
Import Qavp QcIR Qbls QcfU QbEG Qcq8 Qauq QaCv.

Import QcIS Q7C Qapy Qdb.
Definition erase_mark(p:prog 64):=same_digest p(function_body guestFn_clear_account_preserving_balance).
Definition erase_free (f:mlstring):=negb(named (List.map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"]) f).
Definition pre_erase (f:mlstring):=negb(bool_decide(f=settlement_name true)).
Example via_tx:forallb(through_entry [strlit "process_transaction"] erase_mark pre_erase)(functions guestAst)=true /\
excludes_site erase_mark pre_erase QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(excluded_entry erase_mark erase_free)(functions guestAst)=true /\
forallb(fun q=>negb(erase_mark q))(Qdb.subs tx_body)=true /\
forallb(fun f=>erase_free f ||bool_decide(f=settlement_name true))(Qdb.callees tx_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem live_clears:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call (set_clock k s0) (function_body guestFn_clear_account_preserving_balance) e ->cheap_destroys (function_body guestFn_clear_account_preserving_balance) e).
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_facts live_writer)).
intros input ctxt s0 k (Facts & Work) e Path.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
assert(Mark:erase_mark(function_body guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(through_calls [strlit "process_transaction"] erase_mark pre_erase (proj1 via_tx) _ _ _ _ (proj1 M) (proj2 via_tx) Path Mark)
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(Qaqq.named_body x _ args b ls rt tx_body Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed & No & Calls).
destruct(first_called_scope _ _ _ _ Inside)as[L|(a & z & g & xs & p & ys & sh & L & H & Ent & Rest)].
- pose proof(proj1(forallb_forall _ _)No _ (Qdb.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _ (calls_callees _ _ _ _ (Qdb.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+ pose proof(lreach_code _ (set_locals ls(dec_clock x)) _ _ (proj1 Mx)L)as C.
pose proof(excluded_body _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(excluded_reach _ _ Closed p (set_locals ys(dec_clock z)) _ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+ apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u (reached_trans _ _ _ _ _ _ Rest R)).
Qed.
End Qc6w.

Module QdLu.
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
Import QN QT Qhm QG QQ QJ Qaa Qak Qav QaF QaO QN0 Qaf Qan Qax QgN.

Import QbTo Qblm QbZs QaYF QbnX Qaqr.
Import QQX Qwz QBu QrX Qsc Qvz QFz QDy QKP QaT8 Qbm QwW Qba QaM QaV QbX Qbc QU QaK1 QaRd QxJ QgT Qaa6 Qv3 QY8 QPx Qab.

Import QcfW Qcrj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import Qbxk QaU9.

Import Qc6w Qawa Qavp QUj QyH Q07.
Import ListNotations.
Local Abbreviation Erase:=(function_body guestFn_clear_account_preserving_balance).
Local Abbreviation Commit:=(function_body guestFn_modify_state_commit).
Definition ds:=((strlit "destroy_storage",marked_price)::message_list).
Local Abbreviation Destroy:=(function_body guestFn_destroy_account).
Definition dp:N:=Eval vm_compute in match counted_quote (full_over ds) 2 Destroy with Some n=>n|None=>0 end.
Definition ads:=((strlit "destroy_account",dp)::ds).
Definition cp:N:=Eval vm_compute in match counted_quote (full_over ads) 2 Commit with Some n=>n|None=>0 end.
Definition cs:=((strlit "modify_state_commit",cp)::ads).
Definition ep:N:=Eval vm_compute in match counted_quote (full_over cs) 2 Erase with Some n=>n|None=>0 end.
Definition es:=((strlit "clear_account_preserving_balance",ep)::message_list).
Definition live_row:N:=Eval vm_compute in match marked_quote [] (full_over es) deletion_row with Some n=>n|None=>0 end.
Print cp. Print ep. Print live_row.
Lemma live_row_ok {F} root (start:state 64 F):
List.Forall (given_on root start) message_list ->
(forall e,reached root start Erase e ->cheap_destroys Erase e) ->
reached_budget root start deletion_row live_row.
Proof.
intros L A.
assert(E:reached_budget root start Erase ep).
{ intros s r t k At M Ev Nt W.
assert(S:List.Forall (given_on Erase s) message_list).
{ rewrite List.Forall_forall;intros x I ps p sh Decl u o v h R.
exact(proj1(List.Forall_forall _ _) L x I ps p sh Decl u o v h (reached_trans _ _ _ _ _ _ At R)). }
assert(D:List.Forall (given_on Erase s) ds).
{ constructor;[|exact S]. refine(given_one _ _ "destroy_storage" destroy_program marked_price _ _).
- vm_compute;reflexivity.
- intros u o v h R _;exact(A s At u R o v h). }
assert(B:List.Forall (given_on Erase s) ads).
{ constructor;[|exact D]. refine(given_one _ _ "destroy_account" Destroy dp _ _).
- vm_compute;reflexivity.
- refine(reached_counted_quote _ _ _ 2 (full_over_ok _ _ _ D) _ _ _);vm_compute;reflexivity. }
assert(C:List.Forall (given_on Erase s) cs).
{ constructor;[|exact B]. refine(given_one _ _ "modify_state_commit" Commit cp _ _).
- vm_compute;reflexivity.
- refine(reached_counted_quote _ _ _ 2 (full_over_ok _ _ _ B) _ _ _);vm_compute;reflexivity. }
refine(reached_counted_quote _ _ _ 2 (full_over_ok _ _ _ C) Erase ep _ s r t k (reached_root _ _) M Ev Nt W);vm_compute;reflexivity. }
assert(G:List.Forall (given_on root start) es).
{ constructor;[|exact L]. refine(given_one _ _ "clear_account_preserving_balance" Erase ep _ E);vm_compute;reflexivity. }
refine(marked_quote_ok root start [] _ (full_over_ok _ _ _ G) (List.Forall_nil _) _ _ _);vm_compute;reflexivity.
Qed.
End QdLu.

Module Qcsg.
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
Import QN QT Qhm QG QQ QJ Qaa Qak Qav QaF QaO QN0 Qaf Qan Qax QgN.

Import QbTo Qblm QbZs QaYF QbnX Qaqr.
Import QQX Qwz QBu QrX Qsc Qvz QFz QDy QKP QaT8 Qbm QwW Qba QaM QaV QbX Qbc QU QaK1 QaRd QxJ QgT Qaa6 Qv3 QY8 QPx Qab.

Import QcfW Qcrj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import Qbxk QaU9.
Import QdLr QdLu Qc6w.
Definition band_tx_rate:N:=3200000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan (below (strlit "i") del_exp) deletion_row (empty_row item_price) live_row deletion_rows_limit.
Lemma del_paid_is:paid_scan (below (strlit "i") del_exp) deletion_row (empty_row item_price) live_row deletion_rows_limit=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>returns_paid band_tx_rate QG.entry_call (set_clock k s0) QaYF.del_loop del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>deletion_bound (set_clock k s0) deletion_rows_limit)) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ (covered_lists A B) (covered_both _ _ Dels live_clears)))).
intros input ctxt s0 k (Facts & (L & _) & Count & Live);unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(full_over_ok QG.entry_call (set_clock k s0) message_list L)as E.
rewrite <-del_paid_is;refine(del_loop_paid _ M band_tx_rate item_price live_row deletion_rows_limit _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps & rt & D);exact(E _ ps item_program rt item_price D item_price_is).
- exact(live_row_ok _ _ L Live).
Qed.
End Qcsg.

Module QbZ2.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Import QaV3 Qa5e QbY QbA QaYG.
Import HostMemory.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QrX Qsc Qvz QVW Qao Qaf QazH Qblo QbeM QbiF.
Open Scope N_scope.
Import Qa2y QbA4 Qaic QxJ.
Import QbiI Qa9H Qbxo QbJq Qb6W QbEU.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid builder_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) (covered_both _ _ economical_rate covered_row)))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at builder_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(rate_at witness_rate builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(paid_inside _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(reached_trans _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 


End Facts.
Print fixed_builder.
Print scan_base.
End QbZ2.

Module QcIT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
 
Theorem allocated_slot_limit {F}(s u:state 64 F) keys n:
has_word s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->
mapped s ->heap_ptr_at s keys ->2701132496<=w2n keys ->w2n keys<=w2n heap_limit ->
child_run after_listed_rows s key_allocation_tail u ->w2n n<=4839567.
Proof.
intros Nk Small M H Bottom Fit Edge.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u key_to_fields_route (proj1 M) Edge) as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
cbn [extra.OPT_MMAP] in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b) as[x|] eqn:V;[|discriminate A].
injection A as <-.
destruct(addition_inputs _ _ _ _ V) as(p & r & Prod & Eight & ->).
cbn [eval] in Eight;injection Eight as <-.
cbn [eval extra.OPT_MMAP] in Prod;rewrite Nk in Prod;injection Prod as <-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite <-(n2w_w2n n) at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st z _ ret (proj1 M) eq_refl Call) as(h & Ptr & Space & Lim & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite Bytes in Space;change(w2n heap_limit)with 2952790016 in Lim;lia.
Qed.
End QcIT.

Module Qc6x.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Import panLang.
Import QCj QUM QXn Qp5 QKL QU7 QcT Qav QVe QVR Qfy Qbg QbH QT.
Import QaP QJ6 Qag.
Import QVC Qmb QXQ QWP QHD QaL Qkp Qml Qax Qby Qn7 Qat ProtectedGlobal QaW Qao Qxi QbJ.
Import QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qck.
Import QZa QZb QF3 QhZ Qn9 Qdr QmF.
Import Q0k QQ0 QYj QUN QLW Qb7 QZ1 Qbu.
Import QXR QOd Qeu Q0J QGF QbP Qjp QaY.
Import extra.
Import Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QbF.
Import Q4W Qzj.
Import Q2v QpA.

Import Qaln Qam5 Q6V Qagm.
Import QanT QafX Qau.
Import Qam6 Qam7 Qamz QahI QalS.
Import QfU QQ0 QI8 QJ6.
Import QbW.
Import QXR QamS Q99 Qoh Qku QJ7 QGE.
Import Qi8 Q8n Q8G.
Import QdE.
Import Qaao.
Import Q48 Qga Qbr QaV QkA QS4.
Import Q8m Qah7 Q2O QLl Qah QfL Qbb QHD Q6u QF3.
Import QaeN Qag3 QdJ Qkf Qla Qcd Q7V.
Import QLW.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb4 Qqu QlZ QcC QbZ QtO QEO QmF QY Qad Qae QdW Qay.
Import QkP Qac QH7 QQt QHa.
Import Qml QhZ QMj QbI Qas QdH QaL QeC Qa5 Qjp Qbx Qat Q0f Qcy Qbh QaA QaY QbA.
Import Parameters.
Import QIb QdH QbI Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qag5 QF3.
Import Qao Qml QbZ QcC QaA Qau Qcz Qai.
Import Q6V Qaes QafK QdE.
Import Qamn QamA.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem decoded_environment_floor input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts) /\2701132496<=w2n decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Q8m.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
split;[|change(2701132496<=w2n bs)in Sponge;lia].
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.
End Qc6x.

Module QcIU.
Import QMP.
Import QIr.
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
Import QaA Qast Qar8 QarQ QaqV Qc4 QRe Qb1 Q8k Qb4 QT Qah QU Qaa1 QbZ QcV Qav QGG QF4 Qn9 Qr7 Qap QFG Qak QaP Qta QdN Qbb Qcd QarR QQ QWx QIf Qoh Qab Qai Qaf QJ QnA Qac QoI QS4 Qaa QN QG Qaz Qbv Qac2 Q6G QMa Qao Qkv.
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr QEp QaiO QdE Qnb Qai8 QY QhZ QHG Qa5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qv1 QPd QalK Qamo QeF.
Import QSM QdE.
Import QzH.
Import Q1l QaMF QaME QamA Q7K QS7 Q8l.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import Qc6x QaXf.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QaP QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QLW QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QdE QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw QHD Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Definition decoded_count {F}(u:state 64 F) := exists m,
has_word u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64 /\
(0<m ->exists tx,2701132496<=w2n tx /\located_widths u tx /\gas_cell u tx 216=panSem.Word(n2w m)).
Theorem decoded_count_at input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
later_system_returns start(cut+1) ->later_transaction_returns start(cut+1) ->timed_package_residuals64 start(cut+1) ->
reached QG.entry_call start address_array_allocation u ->cut+1<=clock u ->heap_ptr_at u array ->decoded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(array_site_origin start u M Ru)as(en & mid & e & Ren & Fresh & Way & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(transaction_entry_state input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b & bo & arr & pl & rows & n & bs & ws & Rb & Pl & _ & _ & Places & Sponge & Cat & St).
pose proof Places as(b2 & _ & _ & _ & _ & Sw & Low & _ & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(reached_transaction_history_path start en M Ren)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(systems_before_loop start init0 M Seen)as(b3 & At & ToLoop).
pose proof(unique_beacon_call_state start b b3(proj1 M)Rb At)as <-.
pose proof(path_clock_bound _ _ _ _ ToEn).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist & Gap & Span).
pose proof St as(((Cat2 & _) & _) & _).
destruct(guarded_transaction_loop input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _);exact N) Hist Gap)
as(Init & Body & Mb & Seed & Sp & BsBo & BoArr & KeyEnd & (KW & RetAt) & Bs88 & BeforeKey & KeyBound & Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(decoded_environment_floor input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia)) Input Ren Fresh Way ltac:(lia) Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_ & _ & _ & _ & tx & ts & Name & Ne & H & _ & Keep & (Keys & Band) & Floor).
assert(Re:reached QG.entry_call start environment_allocation e).
{ eapply reached_trans;[exact Ren|rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(allocation_listed_rows start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia) Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu & Ku & m & Nal & Size & Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx;exact(conj Floor(conj (proj1 Ku) Field)).
Qed.
End QcIU.

Module QcIV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.

Import QSU QaCC.
Lemma decoded_rows_fit {F}(s:state 64 F) tx hp n:
2701132496<=w2n tx -> located_widths s tx ->
gas_cell s tx 216=panSem.Word(n2w n) -> heap_ptr_at s hp ->
w2n hp+(n+1)*8<=2952790016 -> n<=7864300.
Proof.
intros Low (p & c & ws & _ & H & _ & _ & _ & (a & f & sp & (A & _) & _ & _ & Top) & Bot) N Hptr Fit.
unfold heap_ptr_at in Hptr;rewrite Hptr in A;injection A as <-.
rewrite N in H;injection H as <-.
destruct(N.le_gt_cases n 7864300)as[Yes|No];[exact Yes|].
assert(V:w2n(@n2w 64 n)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
rewrite V in Top,Bot.
pose proof(Top(n2w 0)ltac:(change(0<n);lia))as BaseP.
specialize(Bot(n2w 0)ltac:(change(0<n);lia)).
specialize(Top(n2w 7864300)ltac:(change(7864300<n);lia)).
unfold row_field in Bot,Top,BaseP.
rewrite <-(n2w_w2n p),word_mul_n2w,!word_add_n2w,w2n_n2w in Bot,Top,BaseP.
change(2701132496<=w2n tx)in Low.
change(w2n tx+400<=(w2n p+16) mod 18446744073709551616)in Bot.
pose proof(w2n_lt p)as L;change(w2n p<18446744073709551616)in L.
assert(B:w2n p+16<18446744073709551616).
{ destruct(N.lt_ge_cases (w2n p+16) 18446744073709551616);[assumption|].
rewrite N.mod_eq in Bot by discriminate.
pose proof(N.div_le_lower_bound (w2n p+16) 18446744073709551616 1 ltac:(discriminate) ltac:(lia));lia. }
rewrite N.mod_small in Bot by exact B.
change((w2n p+16) mod 18446744073709551616+8<=w2n hp)in BaseP;rewrite N.mod_small in BaseP by exact B.
change((w2n p+188743216) mod 18446744073709551616+8<=w2n hp) in Top.
destruct(N.lt_ge_cases (w2n p+188743216) 18446744073709551616).
- rewrite N.mod_small in Top by assumption;lia.
- lia.
Qed.
End QcIV.

Module Qc6y.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import QSU Qb0l Q5t.
Lemma returned_floor_tokens {F} (s t:state 64 F) ret n r ws:
has_word s nkey n ->has_word s recipient r ->has_word s tokens_key(n2w(list_tokens ws)) ->
evaluate(floor_suffix,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+list_tokens ws)*16+(12000+w2n r)))].
Proof.
intros Nn R Tok E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & A & B & _).
cbn [eval OPT_MMAP] in A;change(eval s (loc "data_n")=Some(ValWord n)) in Nn.
change(FLOOKUP(locals s)(strlit "data_n")=Some(ValWord n)) in Nn;rewrite Nn in A;injection A as <-.
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & C & D & _).
cbn [eval OPT_MMAP set_var set_locals locals] in C;rewrite !FLOOKUP_UPDATE in C.
unfold has_word,tokens_key in Tok;rewrite Tok in C;injection C as <-.
lazymatch type of D with evaluate(_,?st)=_=>set(base:=st) in * end.
assert(Rec:has_word base recipient r) by (unfold base,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact R).
assert(Total:has_word base (strlit "total_floor_tokens") ((n*n2w 4)+n2w(list_tokens ws))%w).
{ unfold base,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof(intrinsic_base_return base z ret r _ Rec Total D) as H.
destruct H as (v & ->);exists v;f_equal.
rewrite <-(n2w_w2n n) at 1;rewrite <-(n2w_w2n r) at 1.
repeat rewrite (proj1 WORD_ADD_0);repeat first [rewrite word_mul_n2w|rewrite word_add_n2w].
replace (w2n n*4) with (4*w2n n) by lia;reflexivity.
Qed.

Lemma legacy_access_tokens {F} (s t charge:state 64 F) ret:
eval s(tx_field 0)=Some(ValWord(n2w 0)) ->
evaluate(recipient_tail,s)=(Some(panSem.Return ret),t) ->
caller_path fee_mark auth_path charge recipient_tail s ->
has_word charge tokens_key(n2w 0).
Proof.
intros Tag E Path;rewrite access_segment_shape in E,Path.
destruct(returned_decl _ _ _ _ _ _ _ E) as (a & end_ & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A) as (b & z & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Fields:forall off,eval start(tx_field off)=eval s(tx_field off)).
{ apply same_tx_fields;[unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(SkipBranch:evaluate(If table_test table_arm Skip,start)=(None,start)).
{ rewrite evaluate_eqn;cbn [evaluate_body table_test eval];fold(eval start(tx_field 0));rewrite Fields,Tag.
change(evaluate(Skip,start)=(None,start));rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate,SkipBranch in B.
destruct(returning_sequence apply_tokens _ _ _ _ eq_refl B) as (after & Pay & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & final & [= <-] & End & _).
lazymatch type of End with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Enter:caller_path fee_mark auth_path entry
(Dec access_key One (Const(n2w 0))(Dec tokens_key One (Const(n2w 0))
(Seq(If table_test table_arm Skip)(Seq apply_tokens authorization_decl)))) s).
{ unfold start in *;unfold entry;eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact SkipBranch|];eapply after_seq;[reflexivity|exact Pay|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity. }
rewrite <-(caller_mark_unique _ _ _ _ _ Enter _ Path).
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(locals after)tokens_key=Some(ValWord(n2w 0))).
rewrite(QaM.framed_sound tokens_key apply_tokens eq_refl _ _ _ Pay Logic.I).
unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem intrinsic_floor_receipt {F} (s t:state 64 F) ret:
mapped s ->evaluate(intrinsic_body,s)=(Some(panSem.Return ret),t) ->
exists ws n r v,table_receipt s ws /\ (eval s(tx_field 0)=Some(ValWord(n2w 0)) -> ws=[]) /\ n<=window_budget 1 /\r<=12000 /\
ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*n+list_tokens ws)*16+(12000+r)))].
Proof.
intros M E;destruct(calldata_recipient_segment _ _ _ M E) as (a & z & n & d & r & i & R & Seg & TxA & Ma & Prices).
destruct(checked_prefix_path _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg) as (charge & last & Path & Rc & Slots & Work).
assert(Ma':mapped a) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
destruct(access_segment_price a z ret Ma' Seg) as (ws & q & fin & Receipt & Qpath & _ & _ & _ & Tok).
pose proof(caller_mark_unique _ _ _ _ _ Qpath _ Path) as ->.
assert(Chosen:exists widths,table_receipt a widths /\ (eval a(tx_field 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ has_word charge tokens_key(n2w(list_tokens widths))).
{ destruct(classical_dec(eval a(tx_field 0)=Some(ValWord(n2w 0)))) as [Legacy|Typed].
- exists [];split;[left;auto|split;[auto|exact(legacy_access_tokens a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as (ws & Receipt & Chose & Tok).
destruct(returning_sequence auth_branch floor_suffix charge last ret eq_refl Work) as (mid & B & Tail).
destruct Prices as (Nn & _ & Rec & _ & Size & _ & Cap & _).
assert(Nmid:has_word mid nkey n).
{ unfold has_word;rewrite(QaM.framed_sound nkey auth_branch eq_refl _ _ _ B Logic.I),(Slots nkey (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:has_word mid recipient r).
{ unfold has_word;rewrite(QaM.framed_sound recipient auth_branch eq_refl _ _ _ B Logic.I),(Slots recipient (or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:has_word mid tokens_key(n2w(list_tokens ws))) by (unfold has_word;rewrite(QaM.framed_sound tokens_key auth_branch eq_refl _ _ _ B Logic.I);exact Tok).
destruct(returned_floor_tokens mid _ ret n r ws Nmid Rmid Tmid Tail) as (v & Value).

assert(Fa:forall off,eval a(tx_field off)=eval s(tx_field off)) by (apply same_tx_fields;[exact TxA|exact Ma|exact(reached_domain _ _ _ _ R)]).
exists ws,(w2n n),(w2n r),v;split;[|split;[rewrite <-(Fa 0);exact Chose|auto]].
unfold table_receipt in *;destruct Receipt as [(-> & Tag)|(p & k & Addr & Nrows & Rows)].
- left;rewrite <-Fa;auto.
- right;exists p,k;rewrite <-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma) as Mem;change(memory a=memory s) in Mem;rewrite <-Mem;exact Rows.
Qed.
End Qc6y.

Module QdLv.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import QSU Qb0l.
Import Qc6y QV6 QYG QY Qk0 Q5t QZ0.

Theorem admitted_rows {F} (s t:state 64 F) tx ret p count widths:
has_word s(strlit "tx")tx -> mapped s -> evaluate(validate_body,s)=(Some(panSem.Return ret),t) ->
eval s(tx_field 0)<>Some(ValWord(n2w 0)) ->
gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros Tx M Run Tag Base Num Len Keys Stored;pose proof(proj1 M) as C.
destruct(validate_gas_terms _ _ _ C Run)as(gas & reg & fl & _ & Val & _ & _ & Limit).

destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as (vs & pc & ls & rt & val & z & endst & Args & L & R & Calc & Cont & Tail).
assert(D:FLOOKUP guest_table(strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(intrinsic_body,Comb[One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L) as ->.
pose proof(transaction_parameter s _ _ _ _ _ _ _ Args D C L) as Param.
set(child:=set_locals ls(dec_clock s)) in *.
assert(Local:has_word child(strlit "tx")tx) by (unfold has_word,child;cbn [set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(intrinsic_floor_receipt child z val M Calc)as(ws & n & r & v & Receipt & _ & Data & Rec & ->).
pose proof(receipt_address_limit _ _ Receipt) as Rows.
assert(Same:widths=ws).
{ destruct Receipt as [(_ & Zero)|(q & m & Q & NumM & Cells)].
- exfalso;apply Tag;rewrite <-(same_tx_fields child s (eq_trans Local (eq_sym Tx)) eq_refl eq_refl 0);exact Zero.
- pose proof(table_field_read _ _ _ _ Local Q)as Bq.
pose proof(table_field_read _ _ _ _ Local NumM)as Bm.
change(gas_cell s tx 208=panSem.Word q)in Bq;change(gas_cell s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as <-;rewrite Num in Bm;injection Bm as <-.
eapply read_stored_widths;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws.

destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail) as (u & last & _ & Slots & End).
apply returned_expression in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret) in End.
rewrite(Slots _ (or_introl eq_refl)) in End;cbn [set_var set_locals locals] in End;rewrite FLOOKUP_UPDATE in End.
injection End as <-;unfold intrinsic_tuple in Val;injection Val as _ <-.
change(window_budget 1) with 31104957929 in Data;change(window_budget 24) with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec Len.
change (w2n(n2w((4*n+list_tokens widths)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216) in Limit.
rewrite w2n_n2w in Limit;unfold list_tokens in Limit.
rewrite N.mod_small in Limit by(change(dimword 64) with 18446744073709551616;lia).
pose proof(N.le_min_r (w2n gas) 16777216);lia.
Qed.
End QdLv.

Module QcIW.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import QSU Qb0l.
Import Qc6y QV6 QYG QY Qk0 Q5t QZ0.

Import QdLv QHD.
Theorem charge_rows {F} mark target (u s:state 64 F) tx p count widths:
mapped s ->has_word s(strlit "tx")tx ->
mark charge_binding=false ->caller_path mark target u charge_binding s ->
eval s(tx_field 0)<>Some(ValWord(n2w 0)) ->
gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros M Tx No Path Tag Base Num Len Keys Stored.
unfold charge_binding in No,Path.
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ No Path) as(pc & ls & rt & v & z & (vs & Args & L & _) & Calc & _).
assert(D:FLOOKUP guest_table(strlit "validate_transaction")=Some
([(tx_key,One);(sender_key,One)],(validate_body,Comb[One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L) as ->.
pose proof(transaction_parameter s _ _ _ _ _ _ _ Args D (proj1 M) L) as Param.
set(child:=set_locals ls(dec_clock s)) in *.
assert(Local:has_word child(strlit "tx")tx) by (unfold has_word,child;cbn [set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
refine(admitted_rows child z tx v p count widths Local M Calc _ Base Num Len Keys Stored).
rewrite(same_tx_fields child s (eq_trans Local (eq_sym Tx)) eq_refl eq_refl 0);exact Tag.
Qed.
End QcIW.

Module QcIX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Qml QN QT Qab Qaa Qak Qav QU QUM Qao Qp5 QVR Q0k QLW Qb7 QZ1 Qbu QHD QaL QUN Qxi QlU QKL QaP Qai Qae Qad QWP Qat Qag QcT Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcIW Qk0 QSU QY Q5t QV6.
Local Abbreviation charge:=(binding_name "intrinsic").
Definition funded_widths {F}(s:state 64 F) tx:=
gas_cell s tx 0<>panSem.Word(n2w 0) ->
forall p n widths,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->
list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n n+2048*slots widths<=16777216.
Lemma charge_checks:
first_before charge price (transaction_after_fresh false)=Some charge_binding /\
spine_slot price (strlit "tx") charge_binding=true /\
read_only validation (before_mark price charge_binding)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem price_funded {F}(start m p:state 64 F)tx:
mapped start ->reached QG.entry_call start(transaction_after_fresh false)m ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
has_word p(strlit "tx")tx ->funded_widths p tx.
Proof.
intros M R Path Name Tag a n widths Base Count Len Keys Stored.
destruct charge_checks as(First & Slots & Read).
destruct(split_caller_path charge price _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ R (cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:has_word s(strlit "tx")tx)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(before_mark_state _ _ _ _ _ Tail)as(last & Before & Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact validation_read_only).
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1 Ms) Before)as Kept.
pose proof(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold gas_cell in Tag,Base,Count;rewrite Mem in Tag,Base,Count,Stored.
refine(charge_rows price admission_binding p s tx a n widths Ms Tx eq_refl Tail _ Base Count Len Keys Stored).
intro Zero;exact(Tag(table_field_read _ _ _ _ Tx Zero)).
Qed.
End QcIX.

Module Qcgz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Qml QN QT Qab Qaa Qak Qav QU QUM Qao Qp5 QVR Q0k QLW Qb7 QZ1 Qbu QHD QaL QUN Qxi QlU QKL QaP Qai Qae Qad QWP Qat Qag QcT Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcIW Qk0 QSU QY Q5t QV6.
Import QcIX QZ QaCC QYG.
Definition priced_rows {F}(s:state 64 F) tx:=
exists a n widths,gas_cell s tx 208=panSem.Word a /\gas_cell s tx 216=panSem.Word n /\
list.LENGTH widths=w2n n /\stored_widths(memory s)a 0 widths /\
(gas_cell s tx 0<>panSem.Word(n2w 0) ->12000+1280*w2n n+2048*slots widths<=16777216).
Lemma price_before {F}(p en:state 64 F) tx hp:
located_widths en tx ->heap_ptr_at en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
funded_widths p tx ->priced_rows en tx.
Proof.
intros(a & n & widths & Base & Num & Len & K & S & (h & fp & sp & Ph & _ & Above & Region) & Low) H Words Fund.
unfold heap_ptr_at in H;rewrite (proj1 Ph) in H;injection H as <-.
assert(Header:forall i,i<=216 ->gas_cell p tx i=gas_cell en tx i).
{ intros i B;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact S|]]]].
intros Tag;refine(Fund _ a n widths _ _ Len K _);try (rewrite Header by lia;assumption).
apply(transport_widths (memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qcgz.

Module QdLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgu Qci QY QlR QaC QaM Qn0 Qrs QuT Qaa QN QkN Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYr QZ Qp4 Qa6 QaI Qat Qsv.
Import QXk QaB QaZ QbQ Qfn Qba QaL Qd0 QcR Qao Qcp.
Import panProps.
Import QUb QRk Qa0 QJ Qba.
Import QTS QcWD Qk0 QSU QYG.
Import QaWW Qcgz.

Import QTT QaCC Qax Qae Qad.
Theorem funded_key_count {F}(s t:state 64 F) tx records array n be key:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "tx")tx ->has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
decoded_address_inputs s tx records array array n ->
(priced_rows s tx /\gas_cell s tx 0<>panSem.Word(n2w 0) /\located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n)) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
exists k,has_word t(strlit "nkeys")(n2w k) /\k<=8186.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source (q & u & [= <-] & Edge & Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n /\slots ws<=8186 /\stored_widths(memory s)records 0 ws /\
forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array).
{ destruct Source as((p & count & ws & P & Q & Len & Stored & Fund) & Tag & (p2 & c2 & ws2 & P2 & Q2 & _ & _ & _ & (h & fp & sp & (Heap & _) & _ & _ & Range) & _) & Slot).
rewrite P in P2;injection P2 as <-;rewrite Q in Q2;injection Q2 as <-.
specialize(Fund Tag);assert(Bound:slots ws<=8186)by lia.
unfold gas_cell in P;rewrite(proj1 Rows) in P;injection P as <-.
rewrite Slot in Q;injection Q as <-;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
assert(Cast:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws & Len & Max & Widths & Region).
destruct(address_array_reserved s u array n C Hp Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
exists(slots ws);split;[|exact Max].
assert(Max0:slots ws<=92274688)by lia.
apply(count_before_key_allocation u t tx records array (heap_next array(n2w((n+1)*8))) n be key ws);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold decoded_address_inputs in *;rewrite Mem;destruct Rows as(H & R & All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I) as(B & k & Cell & K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End QdLw.

Module QdLx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Qml QN QT Qab Qaa Qak Qav QU QUM Qao Qp5 QVR Q0k QLW Qb7 QZ1 Qbu QHD QaL QUN Qxi QlU QKL QaP Qai Qae Qad QWP Qat Qag QcT Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcIW Qk0 QSU QY Q5t QV6.
Import QcIX QZ QaCC QYG.
Import Qcgz.
Lemma price_forward {F}(en p:state 64 F) tx hp:
located_widths en tx ->heap_ptr_at en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
priced_rows en tx ->priced_rows p tx.
Proof.
intros(b & m & ws & B & M & L & K & S & (h & fp & sp & Ph & _ & Above & Region) & Low) H Words
(a & n & widths & Base & Num & Len & Rows & Fund).
rewrite Base in B;injection B as <-;rewrite Num in M;injection M as <-.
unfold heap_ptr_at in H;rewrite (proj1 Ph) in H;injection H as <-.
assert(Header:forall i,i<=216 ->gas_cell p tx i=gas_cell en tx i).
{ intros i Bound;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[|exact Fund]]]].
apply(transport_widths (memory en));[exact Rows|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End QdLx.

Module QdLy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Import panLang.
Import QCj QUM QXn Qp5 QKL QU7 QcT Qav QVe QVR Qfy Qbg QbH QT.
Import QaP QJ6 Qag.
Import QVC Qmb QXQ QWP QHD QaL Qkp Qml Qax Qby Qn7 Qat ProtectedGlobal QaW Qao Qxi QbJ.
Import QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qck.
Import QZa QZb QF3 QhZ Qn9 Qdr QmF.
Import Q0k QQ0 QYj QUN QLW Qb7 QZ1 Qbu.
Import QXR QOd Qeu Q0J QGF QbP Qjp QaY.
Import extra.
Import Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QbF.
Import Q4W Qzj.
Import Q2v QpA.

Import Qaln Qam5 Q6V Qagm.
Import QanT QafX Qau.
Import Qam6 Qam7 Qamz QahI QalS.
Import QfU QQ0 QI8 QJ6.
Import QbW.
Import QXR QamS Q99 Qoh Qku QJ7 QGE.
Import Qi8 Q8n Q8G.
Import QdE.
Import Qaao.
Import Q48 Qga Qbr QaV QkA QS4.
Import Q8m Qah7 Q2O QLl Qah QfL Qbb QHD Q6u QF3.
Import QaeN Qag3 QdJ Qkf Qla Qcd Q7V.
Import QLW.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb4 Qqu QlZ QcC QbZ QtO QEO QmF QY Qad Qae QdW Qay.
Import QkP Qac QH7 QQt QHa.
Import Qml QhZ QMj QbI Qas QdH QaL QeC Qa5 Qjp Qbx Qat Q0f Qcy Qbh QaA QaY QbA.
Import Parameters.
Import QIb QdH QbI Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qag5 QF3.
Import Qao Qml QbZ QcC QaA Qau Qcz Qai.
Import Q6V Qaes QafK QdE.
Import Qamn QamA.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Import QcIX Qcgz QaQY.
Theorem paid_environment_floor input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts) /\2701132496<=w2n decoded /\ priced_rows en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Q8m.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:has_word p(strlit "tx")decoded).
{ unfold has_word in Et|-*;rewrite (spine_slot_sound _ _ _ _ _ (strlit "tx") Tail eq_refl) in Et;exact Et. }
destruct(process_decoder_boundary_range start en lower decoded M At Te Input Named)as(_ & Pre & _).
refine(price_before p en decoded hp Pre (proj1 Ap) _ (price_funded start m p decoded M Rm Head TpName)).
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.
End QdLy.

Module QdLz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu QcI QbhF QHD QaL QlU Qbr9 QeT QqL Qah Qga Qaa QZ Qbfv Qzj QTT QaB Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qba QY QJI Qaj Qa0 Qbq Qci Qc9 QbQ QC8 QaCC Qcyc.
Import QaQN.

Lemma flag_run {F}(s z:state 64 F) val tx:
has_word s(strlit "tx")tx ->
evaluate(function_body guestFn_tx_has_access_list,s)=(Some(panSem.Return val),z) ->
gas_cell z tx 0=panSem.Word(n2w 0) ->val=ValWord(n2w 0).
Proof.
intros Name E;unfold guestFn_tx_has_access_list,function_body in E.
rewrite evaluate_eqn in E;cbn [body evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;remember (panLang.Load One (Op Add [Var Local(strlit "tx");panLang.Const(n2w 0)]):exp 64) as arg in E;cbn [eval ValWord] in E.
destruct(eval s arg) as [[[w]| |]|]eqn:R;try discriminate E.
subst arg;destruct(local_field_pointer s (strlit "tx") 0 w R)as(t & T & Cell).
unfold has_word in Name,T;rewrite Name in T;injection T as <-.
unfold ValWord in E;match type of E with context[negb ?x]=>destruct(negb x)eqn:D end;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;unfold fix_clock in E;cbn beta iota in E.
- injection E as <- <-;intro G;change(gas_cell s tx 0=panSem.Word(n2w 0))in G;rewrite Cell in G;injection G as ->;vm_compute in D;discriminate D.
- rewrite evaluate_eqn in E;cbn [evaluate_body eval]in E;injection E as <- <-;intros;reflexivity.
Qed.

Theorem reached_access_tag {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start address_array_allocation s ->
has_word s(strlit "nal")(n2w 0) \/ exists tx n,has_word s(strlit "tx")tx /\has_word s(strlit "nal")n /\gas_cell s tx 216=panSem.Word n /\ gas_cell s tx 0<>panSem.Word(n2w 0).
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ C _ _ Seen)as Ce.
pose proof(zero_decl_edge _ _ _ _ D)as ->.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ (proj2 access_count_route) (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table) Call)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Eval & ->).
assert(Ne:access_count_test<>address_array_allocation)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(second_statement_edge access_count_test address_array_allocation _ _ Ne Edge)as Run.
unfold access_count_test in Run;destruct(if_or_skip _ _ _ _ Run)as[(w & Test & Non & SetRun)| ->].
- destruct(assignment_state _ _ _ _ SetRun)as(v & Read & ->);destruct(scalar_load_word _ _ _ Read)as(n & ->).
destruct(local_field_pointer _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold has_word in Tx|-*;cbn [set_var set_locals locals] in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply bind_same|split;[exact Cell|]]].
intro G;change(gas_cell z tx 0=panSem.Word(n2w 0))in G.
unfold has_word in Tx;cbn [set_var set_locals locals] in Tx;repeat rewrite FLOOKUP_UPDATE in Tx;change(FLOOKUP(locals en)(strlit "tx")=Some(ValWord tx))in Tx.
change(OPT_MMAP(eval(set_var(strlit "nal")(ValWord(n2w 0))en))[Var Local(strlit "tx")]=Some vs)in Args.
assert(Arg:eval(set_var(strlit "nal")(ValWord(n2w 0))en)(Var Local(strlit "tx"))=Some(ValWord tx))by exact Tx.
cbn [OPT_MMAP] in Args;rewrite Arg in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "tx_has_access_list")=Some([(strlit "tx",One)],(function_body guestFn_tx_has_access_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(V:val=ValWord(n2w 0)).
{ eapply flag_run;[|exact Eval|exact G]. unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
subst val.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as Eq;apply Non;exact(eq_sym Eq).
- left;unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdLz.

Module QdLA.
Import QMP.
Import QIr.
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
Import QaA Qast Qar8 QarQ QaqV Qc4 QRe Qb1 Q8k Qb4 QT Qah QU Qaa1 QbZ QcV Qav QGG QF4 Qn9 Qr7 Qap QFG Qak QaP Qta QdN Qbb Qcd QarR QQ QWx QIf Qoh Qab Qai Qaf QJ QnA Qac QoI QS4 Qaa QN QG Qaz Qbv Qac2 Q6G QMa Qao Qkv.
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr QEp QaiO QdE Qnb Qai8 QY QhZ QHG Qa5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qv1 QPd QalK Qamo QeF.
Import QSM QdE.
Import QzH.
Import Q1l QaMF QaME QamA Q7K QS7 Q8l.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import Qc6x QaXf.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QaP QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QLW QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QdE QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw QHD Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import Qcgz QdLx QdLy QdLz QaL1 QaQY.
Definition funded_count {F}(u:state 64 F) := exists m,
has_word u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64 /\
(0<m ->exists tx,has_word u(strlit "tx")tx /\priced_rows u tx /\gas_cell u tx 0<>panSem.Word(n2w 0) /\gas_cell u tx 216=panSem.Word(n2w m)).
Theorem funded_count_at input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
later_system_returns start(cut+1) ->later_transaction_returns start(cut+1) ->timed_package_residuals64 start(cut+1) ->
reached QG.entry_call start address_array_allocation u ->cut+1<=clock u ->heap_ptr_at u array ->funded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(array_site_origin start u M Ru)as(en & mid & e & Ren & Fresh & Way & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(transaction_entry_state input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b & bo & arr & pl & rows & n & bs & ws & Rb & Pl & _ & _ & Places & Sponge & Cat & St).
pose proof Places as(b2 & _ & _ & _ & _ & Sw & Low & _ & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(reached_transaction_history_path start en M Ren)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(systems_before_loop start init0 M Seen)as(b3 & At & ToLoop).
pose proof(unique_beacon_call_state start b b3(proj1 M)Rb At)as <-.
pose proof(path_clock_bound _ _ _ _ ToEn).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist & Gap & Span).
pose proof St as(((Cat2 & _) & _) & _).
destruct(guarded_transaction_loop input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _);exact N) Hist Gap)
as(Init & Body & Mb & Seed & Sp & BsBo & BoArr & KeyEnd & (KW & RetAt) & Bs88 & BeforeKey & KeyBound & Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(paid_environment_floor input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia)) Input Ren Fresh Way ltac:(lia) Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_ & _ & _ & _ & tx & ts & Name & Ne & H & _ & Keep & (Keys & Band) & Floor & Price).
assert(Re:reached QG.entry_call start environment_allocation e).
{ eapply reached_trans;[exact Ren|rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(allocation_listed_rows start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia) Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu & Ku & m & Nal & Size & Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx;split;[exact Nu|split].
- destruct(process_decoder_boundary_range start en (cut+1) tx M Ren ltac:(lia) Input Name)as(_ & Pre & _).
pose proof(price_forward en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
exact(price_forward e u tx old (proj1 Keys)(proj1 Ptr)
(fun a _ End=>environment_to_array_cell start e u a old M Re Tail (proj1 Ptr) End (proj1(proj2 OrdE))) Pe).
- split;[|exact Field].
destruct(reached_access_tag start u (proj1 M) Ru)as[Zero|(t & w & Tx & _ & _ & Tag)].
+ unfold has_word in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+ unfold has_word in Tx,Nu;rewrite Nu in Tx;injection Tx as <-;exact Tag.
Qed.
End QdLA.

Module QbZ3.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import QY8 QaM Qbc Qa1f QbnX Qa1h QYe QaV QbX QPx.
Import QaT8.
Open Scope N_scope.
 
Import QZG QcIT.
Import QcIU QcIV.
Import QdLw QdLA Qcgz.
Definition decoded_at_allocations (start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start address_array_allocation u ->0+1+1<=clock u ->heap_ptr_at u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations (set_clock (k+2) s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock (k+2) s0) in *.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U0 & P0).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U P)as((_ & Facts) & _).
destruct(Facts (N.le_0_l _))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs 0 (N.le_0_l _) U P)as(Txs & _).
pose proof(system_returns_hold input ctxt s0 (k+2) (0+1) D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(funded_count_at input ctxt s0 (k+2) (0+1) u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts (start:state 64 HostMemory.HostMemory):=
(forall m goal x,seq_anchored m goal array_mark address_array_allocation ->spine_slot m (strlit "nal") address_output_builder=true ->
m address_array_allocation=false ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,seq_anchored m goal (binding_name "al_keys") after_listed_rows ->spine_slot m (strlit "nkeys") after_listed_rows=true ->goal<>after_listed_rows ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts (set_clock k s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts (covered_both _ _ covered_rows covered_decoded)))).
intros input ctxt s0 k (D & Facts & Rows0 & Decoded).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock k s0) in *.
assert(Rows:forall u array,reached QG.entry_call start address_array_allocation u ->heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ru Hp;apply(more_states 2 start u array);refine(Rows0 (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) _ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(u & Ru & Path).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & Bottom & Fit).
assert(Ct:funded_count u)by exact(Decoded (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) ltac:(change(0+1+1<=clock u+2);lia) H).
destruct Ct as(n & Nal & Small & Data).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold address_array_allocation in P0.
inversion P0;subst;[exfalso;unfold address_array_allocation in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ address_output_builder _|-_=>
assert(Edge:child_run address_array_allocation u address_output_builder (set_var (strlit "al_addrs") v (set_locals (locals u) mid)))
by(unfold address_array_allocation;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(address_array_reserved u _ array n Cu H Fit Nal Small Edge)as(_ & Room & Lim & _ & _ & Lu).
exists n;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+ change(w2n heap_limit)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx & _ & (p & c & ws & _ & Q & _ & _ & Fund) & Tag & Field).
rewrite Field in Q;injection Q as <-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(t & At & Path).
destruct(recover_route _ _ _ _ _ _ address_array_route (proj1 M) At)as(u & Ru & Way).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & _ & Fit).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n & be & key & Nal & Small & Be & Key & Hi & _ & Data).
assert(Count:exists c,has_word t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(empty_reservation_count u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx & records & Tx & In & Slot216 & Wide).
assert(Ct:funded_count u)by exact(Decoded (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) ltac:(change(0+1+1<=clock u+2);lia) H).
destruct Ct as(n' & Nal' & Fit' & Rows').
unfold has_word in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0 & Tx' & Price & Tag & _).
unfold has_word in Tx';rewrite Tx in Tx';injection Tx' as <-.
exact(funded_key_count u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In (conj Price(conj Tag(conj Wide Slot216))) Way). }
destruct Count as(c & Kc & Lc);exists c;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slot);exact Kc.
+ exact Lc.
Qed.
 
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of warm_mark warm_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q warm_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of copy_mark copy_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q copy_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u slots_loop s ->q<>slots_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of slots_mark slots_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q slots_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start (entry_of warm_mark warm_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct warm_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start (entry_of copy_mark copy_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct copy_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start (entry_of slots_mark slots_loop) x ->exists n,has_word x (strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct slots_anchor as(A & B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:reached_budget QG.entry_call start warm_body row ->
reached_budget QG.entry_call start warm_loop (scan_cost (below (strlit "i") nal_next) warm_body row (address_limit+1)).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_warm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold nal_next in *;cbn [eval OPT_MMAP] in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(local_after (strlit "nal") warm_body st u r w (proj1 loop_shapes) Way X Run)as K;cbn [eval] in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n & H & Le).
exists(n2w (n+1));split;[unfold nal_next;cbn [eval OPT_MMAP];pose proof(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)as K;cbn [eval] in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem copy_loop_work row:reached_budget QG.entry_call start key_outer_body row ->
reached_budget QG.entry_call start copy_loop (scan_cost (below (strlit "i") nal_exp) key_outer_body row address_limit).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_copy)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nal") key_outer_body st u r pos (proj1(proj2 loop_shapes)) Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem slots_loop_work row:reached_budget QG.entry_call start slots_body row ->
reached_budget QG.entry_call start slots_loop (scan_cost (below (strlit "i") nkeys_exp) slots_body row slot_room).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_slots)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nkeys") slots_body st u r pos (proj1(proj2(proj2 loop_shapes))) Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nkeys") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
End Loops.
End QbZ3.

Module Qc6z.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import Qyi Qhx Qhg Qa1 QL2 Q3P Q3D Qjh QadB QJY QaiQ QatE QaD8 QaTj.
Import Q76 QaHE IRBackCapDecoderItems Qa1g Qa6s.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QacG QaTk Q5g QaMT.
Import QbiC Qao Q4N QaK1 QKP.
 
Definition log_loop:prog 64:=While (Cmp Less (Var Local (strlit "i")) (Var Local (strlit "nl")))
(DecCall (strlit "slot") One (strlit "lst_push") [panLang.Load One (Op asm.Add [Var Global (strlit "bo");panLang.Const (n2w 40)]);panLang.Const (n2w 8)]
(Seq (panLang.Store (Var Local (strlit "slot")) (panLang.Load One (Op asm.Add [Var Local (strlit "lp");Panop Mul [Var Local (strlit "i");panLang.Const (n2w 8)]])))
(panLang.Assign Local (strlit "i") (Op asm.Add [Var Local (strlit "i");panLang.Const (n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",cost_only push_price)].
Lemma lp_decl:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_memcpy F:@spec_ok F (strlit "memcpy") (cost_only 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S [Hx Hr].
refine(QacG.memcpy_spec F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with [_;_;panSem.Val(Word n)]=>copy_steps(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold copy_steps,domain_size;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F [(strlit "alloc",_);(strlit "memcpy",_)] 20 _ _ _ (function_body guestFn_lst_push));[tables;[exact(alloc_spec F)|exact(short_memcpy F)]|exact lp_decl|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in *;lia|apply Hr;[unfold push_price,after in *;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n (n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in (w2n (n2w c:word 64)) in change (w2n (n2w c:word 64)) with v in H end;
unfold after,copy_steps,domain_size in *;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in (N.min a b) in change (N.min a b) with v in H end;lia.
Theorem log_loop_work F:@fine_budget F statement_steps log_loop log_loop_price.
Proof.
refine(goes_budget F push_specs 30 _ [strlit "i";strlit "nl";strlit "lp"] _ (push_specs_ok F) _).
intros vs w L;destruct vs as [|i [|nl [|lp [|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change (2421*10^18) with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as [[i]|?|? ?],nl as [[nl]|?|? ?],lp as [[lp]|?|? ?].
1:{ apply(open_loop (fun l _ a=>exists m,l=[(strlit "i",ValWord (i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain (lp+i*n2w 8)%w 8 m /\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a (m & -> & Ch & Co);pose proof(chain_top _ 8 m eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[cbv beta;unfold after in *;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in *;lia].
exists(m+1);split;[rewrite <-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in *;lia]].
match goal with S:ordinaryDomain (lp+(i+n2w m)*n2w 8)%w |- _=>pose proof(cell_place _ S) as P end.
replace(lp+(i+n2w m)*n2w 8)%w with (lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite <-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(chain_next _ 8 m eq_refl Ch P);change(2^63) with 9223372036854775808;lia. }
all:try(match goal with |- goes _ _ (While _ _) ?E ?W ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>l=E /\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]] end).
Qed.
End Qc6z.

Module QcIY.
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
Import Qfu QI2 QH6 Qoq QaG Qad Qae QQ QZ QaI QaC QY QT QN Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition cost_vector {F}(s:state 64 F)l(P:footprint) n cap:=exists hp data,
heap_ptr_at s hp /\vector_words s l data n cap /\0<cap /\n<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n heap_limit /\forall a,P a ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/ w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem pushed_cost_vector {F}(s z t:state 64 F)l P n cap key e rv value:
mapped s ->cost_vector s l P n cap ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
cost_vector t l P (n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M (hp & data & Heap & Words & Pos & Size & Header & (End & Limit) & Sep) Run.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 rv M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(pushed_log_header s z l data hp n cap rv M Heap Limit Fit Size (conj B(conj Len K)) Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
injection Value as <-.
intros writer Val Write.
destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n(if n<?cap then hp else heap_next hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt(if n<?cap then hp else heap_next hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists (if n<?cap then hp else heap_next hp(n2w(8*cap*2))),base;split.
+ unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ Write));exact Frontier.
+ split.
* destruct New as(B' & N' & K');unfold vector_words,gas_cell in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,frame_slot_offset in Clash by(pose proof(w2n_lt base);lia);lia.
* split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & HD & DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End QcIY.

Module Qc6A.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi3 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QaO QaF QgT.
Local Opaque source_work.
Theorem spare_cost {F}(s t:state 64 F) l data n cap esz rv:
has_word s(strlit "l")l ->has_word s(strlit "esz")esz ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
forall k,source_work statement_steps (function_body guestFn_lst_push) s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite source_work_unfold in W.

destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")cap /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold function_body,guestFn_lst_push in W;cbn [work_layer panLang.body] in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn [evaluate_body eval]in W;rewrite Ne,Ce in W;cbn [ValWord word_cmp]in W;rewrite Low in W.
rewrite (evaluate_eqn panLang.Skip) in W;cbn [evaluate_body] in W.
rewrite Ne in W;cbn [ValWord] in W;rewrite Low in W;cbn [negb ValWord] in W.
repeat rewrite (proj2(bool_decide_spec _ )eq_refl)in W.
cbn [negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as <-;vm_compute;discriminate.
Qed.
End Qc6A.

Module QdLB.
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
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd QH6 Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ Qci QbQ.
Import QJP QFO.
Import QcIY.
Import Qc6A QaO QaF QgT.
Local Opaque source_work.
Lemma spare_row_work {F}(s t:state 64 F)bo l (P:footprint) n cap k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->cost_vector s l P n cap ->evaluate(raw_log_row,s)=(None,t) ->
source_work statement_steps raw_log_row s=Some k -> n<cap ->k<=1200.
Proof.
intros M Bo (Dom & Ptr) Live Run W Small.
pose proof(normal_bind_clock _ _ _ _ _ _ _ Run)as Tick.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite source_work_unfold in W;unfold raw_log_row in W;cbn [work_layer]in W;unfold call_work in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp & data & H & (B & Len & K) & Pos & Size & Head & (End & Lim) & _).
assert(Fit:cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(source_work_total statement_steps (function_body guestFn_lst_push)(log_push_entry s l))as(j & J).
pose proof(spare_cost (log_push_entry s l) z l data (n2w n)(n2w cap)(n2w 8) rv eq_refl eq_refl B Len K
ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia) Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold prefix_grade,sum_grades,Qhm.both_cost in W;cbn [option_map]in W;apply same in W;rewrite <-W;match goal with |- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(source_work_total statement_steps p st)as[h A];rewrite A in W;rewrite source_work_unfold in A;cbn [work_layer] in A;
lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold prefix_grade,sum_grades,Qhm.both_cost in A;cbn [option_map]in A;apply same in A;rewrite <-A in W;unfold prefix_grade,sum_grades,Qhm.both_cost in W;cbn [option_map]in W;apply same in W;rewrite <-W;match goal with |- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End QdLB.

Module QdLC.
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
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd QH6 Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ Qci QbQ.
Import QJP QFO.
Import QcIY.
Theorem raw_log_row_count {F}(s t:state 64 F)bo l (P:footprint) n cap:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->cost_vector s l P n cap ->evaluate(raw_log_row,s)=(None,t) ->
cost_vector t l P (n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo (Dom & Ptr) Live Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(pushed_cost_vector s z mid l P n cap (list_slot_name false)(push_store_payload false) rv w M Live Call Val Store)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
End QdLC.

Module QdLD.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkS QFq QuS QFA.
Import Qyi Qhx Qhg Qa1 QL2 Q3P Q3D Qjh QadB QJY QaiQ QatE QaD8 QaTj.
Import Q76 QaHE IRBackCapDecoderItems Qa1g Qa6s.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QacG QaTk Q5g QaMT.
Import QbiC Qao Q4N QaK1 QKP.
Import Qc6z QJP.
Import QdG.
Definition max_push:N:=Eval vm_compute in match normal_quote sharp_lookup raw_log_row with Some k=>k|None=>0 end.
Print max_push.
Lemma log_row_rough F:@fine_budget F statement_steps raw_log_row max_push.
Proof. exact(normal_quote_sound _ (sharp_sound F) raw_log_row max_push ltac:(vm_compute;reflexivity)). Qed.
End QdLD.

Module QcIZ.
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
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd QH6 Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ Qci QbQ.
Import QJP QFO.
Import QcIY.
Import Qc6A QaO QaF QgT.
Local Opaque source_work.
Import QdLB QdLC QdLD QbqJ Qhi.
Definition vector_credit n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition append_limit:N:=250000000000000.
Lemma vector_cap {F}(s:state 64 F)l P n c:cost_vector s l P n c ->
0<c /\n<=c /\c<400000000 /\N.log2 c<64.
Proof.
intros(h & data & _ & _ & Pos & Size & _ & End & _).
change(w2n heap_limit)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem priced_raw_loop {F}(s t:state 64 F)bo l (P:footprint)r k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_loop,s)=(r,t) ->
r<>Some TimeOut -> source_work statement_steps raw_log_loop s=Some k -> k<=append_limit.
Proof.
intros M Bo Cell Slot (hp & data & n & c & V) Run NT W.
set(I:=fun (u:state 64 F)(v:N)=>exists i d,mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
leaf_table_slot u bo 40 l /\cost_vector u l P i d /\v=vector_credit i d).
assert(Init:I s (vector_credit n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold raw_log_loop in Run,W.
enough(B:k<=4+max_push+vector_credit n c)by(unfold append_limit,max_push,vector_credit in *;lia).
refine(spent_loop_work statement_steps _ raw_log_row I max_push _ (vector_credit n c) s r t Init Run NT k W).
intros x m v out z (i & d & Mx & Bx & S & Live & ->) G NZ Tick E Good j J.
pose proof(log_row_rough F (dec_clock x) _ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(no_continue_checked raw_log_row eq_refl _ _ E)|].
destruct(raw_log_row_count (dec_clock x) z bo l P i d Mx Bx S Live E)as(New & Kept).
exists(vector_credit (i+1) (if i<?d then d else 2*d)).
assert(Next:I z(vector_credit (i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(mapped_preserved _ _ _ _ E Mx)|split].
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ E);exact Bx.
- split;[split|split].
+ rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+ unfold gas_cell;rewrite Kept by exact Cell;exact(proj2 S).
+ exact New.
+ reflexivity. }
change(statement_steps (While (panLang.Cmp asm.Less (Var Local (strlit "i")) (Var Local (strlit "nl"))) raw_log_row))with 4.
destruct(vector_cap _ _ _ _ _ Live)as(Pos & Le & Top & Bits).
split;[|split;[exact Next|]].
all:unfold vector_credit,max_push in *;
destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(spare_row_work (dec_clock x) z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End QcIZ.

Module QdLE.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import QY8 QaM Qbc Qa1f QbnX Qa1h QYe QaV QbX QPx.
Import QaT8.
Open Scope N_scope.
Import QbZ3 QXk QUb QaXi.
Definition listed_mark (p:prog 64):bool:=match p with While (Cmp asm.Less _ (Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") && bool_decide(n=strlit "nal")|_=>false end.
Definition listed_seq:=Seq listed_address_loop after_listed_rows.
Definition listed_init:=Dec(strlit "i") One(panLang.Const(n2w 0))listed_seq.
Lemma listed_origin:
(forallb(declaration_origin listed_mark no_origin)(functions guestAst)=true /\guest_sites(immediate_mark listed_mark)QG.entry_call=[listed_seq;listed_address_loop]) /\
sole_parent (heads listed_mark) listed_init /\listed_mark listed_address_loop=true /\guest_sites listed_mark QG.entry_call=[listed_address_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma listed_anchor:seq_anchored (heads listed_mark) listed_seq array_mark address_array_allocation /\
spine_slot (heads listed_mark) (strlit "nal") address_output_builder=true /\heads listed_mark address_array_allocation=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma listed_entry q u s:reached QG.entry_call start q u ->child_run q u listed_address_loop s ->q<>listed_address_loop ->
has_word s (strlit "i") (n2w 0) /\exists n,has_word s (strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct listed_origin as((D & Only) & Par & Hit & _).
pose proof(incoming_edge listed_mark u s q _ D (path_code _ _ (proj1 M) _ _ Ru) Edge Hit)as Mk.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold listed_seq in Edge;inversion Edge;subst;reflexivity).
destruct listed_anchor as(A & B & C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(recover_sole_parent _ _ _ _ _ Par (proj1 M) Ru Hit)as(x & Rx & Step).
unfold listed_init in Step;inversion Step;subst.
match goal with H:eval _ _=_ |- _=>injection H as <- end;apply bind_same.
Qed.
Theorem listed_work row:reached_budget QG.entry_call start address_row_body row ->
reached_budget QG.entry_call start listed_address_loop (scan_cost (below (strlit "i") nal_exp) address_row_body row address_limit).
Proof.
change listed_address_loop with (While (below (strlit "i") nal_exp) address_row_body).
apply counted_sites;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nal") address_row_body st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(listed_entry q u s R E No)as(Z & n & H & Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End QdLE.

Module QdLF.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import Qay QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qab Qao Qi4 Qqq Qch Qdx QcK Qgh Qjr Qcl QaN Qgc.
Import QbX Qck Qalx.
Import QJJ Qi3.
Import QOj Qaj Qci QaZ QbQ Qg7 QhA QkS.
Import QLf QcG QaF QgF QdG.
Definition dst := log_index_address(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):
evaluate(stable_element_store,s)=(None,t) ->
exists data i,has_word s(strlit "stable_lp")data /\ has_word s(strlit "i")(n2w i).
Proof.
unfold stable_element_store;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(log_index_address(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold log_index_address in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qhi QaV QG.
Definition remaining {F}(s:state 64 F):N:=
match eval s dst with Some (Val (panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(stable_copy_body,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(seq_done _ _ _ _ Run)as(u & Put & Step).
destruct(destination _ _ Put)as(data & i & D & I).
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(scalar_load_word _ _ _ V)as[w ->].
destruct(stored_word _ _ _ _ _ _ (log_index_value s _ data i D I) V Put)as(Domain & _).
rewrite(proj2 M)in Domain;apply ordinary_cell in Domain as(_ & Limit).
destruct(assignment_state _ _ _ _ Step)as(v & A & ->).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Iu:has_word u(strlit "i")(n2w i))by(unfold has_word;rewrite Loc;exact I).
rewrite(increment_eval _ _ _ _ Iu)in A;injection A as <-.
unfold remaining,dst;rewrite(log_index_value s _ data i D I).
erewrite(log_index_value _ _ data (i+1)).
- replace ((i+1)*8) with (i*8+8) by lia.
rewrite <-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn [ValWord]. rewrite frame_slot_offset by (change(dimword 64)with 18446744073709551616;lia). lia.
- apply bind_other;[discriminate|unfold has_word;rewrite Loc;exact D].
- rewrite <-word_add_n2w;apply bind_same.
Qed.
Definition row_fee:=Eval vm_compute in match normal_quote (fun _=>None) stable_copy_body with Some n=>n|None=>0 end.
Lemma stable_row {F}:@fine_budget F statement_steps stable_copy_body row_fee.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition stable_limit:N:= statement_steps stable_copy_loop+(statement_steps stable_copy_loop+row_fee)*33806089705.
Lemma stable_budget {F}:@fine_budget F statement_steps stable_copy_loop stable_limit.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold stable_copy_loop in Run,W.
refine(N.le_trans _ _ _ (ranked_fine_work statement_steps _ stable_copy_body
(fun x n=>mapped x /\ n=remaining x) row_fee _ _ s r t (conj M eq_refl) Run NT k W) _).
- intros x n v o y (Mx & ->) G NZ Tick E Good.
split;[intros j J;exact(stable_row (dec_clock x) o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(no_continue_checked stable_copy_body eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances (dec_clock x) y Mx E)|].
exact(conj(mapped_preserved _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l; apply N.mul_le_mono_l; exact B.
Qed.
Definition stable_mark (p:prog 64):bool:=match p with While (Cmp asm.Less _ (Var Local n)) (Seq (Store _ _) _)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:guest_sites stable_mark QG.entry_call=[stable_copy_loop].
Proof. vm_compute;reflexivity. Qed.
Print stable_limit.
End QdLF.

Module Qcsh.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import Qblm.
Import QaV Qaa QPx Qa1f QaT8 QaYF Qa1h QbcQ Qbll Qaqr QYe QY8 QaM.
Import Qv3 QKP QaK1 QaRd QQX QUj Q4N Qwz QDy QarX QaSi Qa6u Qao Qb4 QdG.
Import QaXi QbZ3 Qc6z.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost (below (strlit "i") nal_exp) key_outer_body copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in scan_cost (below (strlit "i") nal_next) warm_body warm_row (address_limit+1).
Definition slots_price:N:=Eval vm_compute in scan_cost (below (strlit "i") nkeys_exp) slots_body slots_row slot_room.
Import QcIZ QJP.
Import QcG QaF QJ QdLE QXk QUb.
Definition listed_row:=Eval vm_compute in match normal_quote (fun _=>None) address_row_body with Some n=>n|None=>0 end.
Lemma listed_quote:normal_quote (fun _=>None) address_row_body=Some listed_row.
Proof. vm_compute;reflexivity. Qed.
Lemma listed_budget {F}:@fine_budget F statement_steps address_row_body listed_row.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact listed_quote]. Qed.
Definition listed_price:=Eval vm_compute in scan_cost (below (strlit "i") nal_exp) address_row_body listed_row address_limit.
Import QdLF.
Definition tx_loops:=[(stable_mark,stable_limit);(listed_mark,listed_price);(copy_mark,copy_price);(inner_mark,key_inner_price);(fixed_mark,fixed_price);(warm_mark,warm_price);(slots_mark,slots_price);(log_mark,append_limit);(del_mark,del_price)].
Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque full_over message_list message_rows row_table row_price marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price.
Theorem tx_loops_ok:row_counts start ->deletion_bound start deletion_cap ->List.Forall (given_on QG.entry_call start) message_list ->
reached_budget QG.entry_call start raw_log_loop append_limit ->loops_priced QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(full_over_ok QG.entry_call start message_list G)as E.
destruct rows_computed as(R1 & R2 & R3 & R4 & R5);destruct single_sites as(S1 & S2 & S3 & S4 & S5 & S6 & S7).
assert(Inner:loops_priced QG.entry_call start inner_loops).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(mark_priced start _ _ _ (proj1 M) S1 (everywhere_reached _ _ _ _ (key_inner_work _))). }
assert(Empty:loops_priced QG.entry_call start []) by apply List.Forall_nil.
pose proof(marked_quote_ok QG.entry_call start inner_loops _ E Inner _ _ (some_value _ _ R1))as B1.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R2))as B2.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R3))as B3.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R4))as B4.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) stable_origin (everywhere_reached _ _ _ _ stable_budget))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) (proj2(proj2(proj2 listed_origin))) (listed_work start M Counts _ (everywhere_reached _ _ _ _ listed_budget)))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S3 (copy_loop_work start M Counts _ B1))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S1 (everywhere_reached _ _ _ _ (key_inner_work _)))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S6 (fixed_loop_work start M _ B4))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S4 (warm_loop_work start M Counts _ B2))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S5 (slots_loop_work start M Counts _ B3))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(mark_priced start _ _ _ (proj1 M) S7 (del_loop_work start M deletion_cap _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End Qcsh.

Module QdLG.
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

Import QEV QaO QaF Qga Qax Qdy Qce QaiK QUc QWx QbB QGE QSw Qa0 Qbm Qail Q9j Qcj QcV Qb4 Qqu QtO QEO QmF QdW QkP QH7 QQt QHa QMj QbI QdH Qbx Q0f Qcy QF3 QSo QSN Qe9 Qcr QcF Qib Qcz Qv5 QqL Qkk QaS Qcv QuB QeT Qaq QT2 QmD QzO QoP Qh1 Qc7 QeA Qyr QTW Qsm QbZ Qsp QlZ Qp3 QcC QtA Qdi Qi8 Qrj QLg Qku Qa2 QaD QaX QXc Qph QeC Qjp Qtr QhZ QTj QKG QzH QaA Qub Q7h Que Qeu Qo3 Qkp Q7P Qmd Qs0 Qby Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qgo Qik Qsh Qrz QlW Qoh Q74 QQ2 QPe QbF QuK Qkv QDj QbJ Q9i Qb1 Qfm QBV QAq Qxw QvI QpN QQR Q8l QKl QnA QRz QNy QOw QaAd Qa0t Q1o QaUw QaY9 Qqq Qmx Qa0s QaHc Qat Qcc QaG QbP QaC QfY QeZ Qdg QcD Qba QaI Qbs Qch Qjc Qf0 QbN Qgc QfE QbY Qeo QG2 QagA QaM QjK QiQ Qih QeY Qb7 Qbu Qbp Quk QeX QbC Qbo QbG Qao QhT Qalx Qtq QFl Qpd QaGk QaWX QLX QkI Qaqd QoI QwE Qa0B QJU QaLT Qfu Qaj QIZ QawE QaPP QaNb Qajy Qaq9 QdK QpG QbS ProtectedGlobal QazA QwP Qbt QxM Qa1G QaF7 Qo0 QVz Qyt QTi QjE Qh2 QjC QS2 QajV QaWp QaRa QkL QbK QbW Qdh Q2y QcA QkG QhR Q4k Qu2 Q33 Qb6 QY Qah QZM Qap QaU QcZ Qto Qp6 QNg Qab QjV Qde QFD QFu Qam Qad QsX QcJ Qcb QX9 QTM QeF Qcd Qbb Qbr Qkj QkX QZS Qhe QhY QjM QdV Qau Q6b Q5W Qdn QmJ QhW QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN QgW Qae Qpq Q4o Qag Qiq QEY Qac QVG Qbj Qbq Qbc QIq Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f Q2S QbU QaY QalL QlU Qaek Qiz Qhu QV5 QaQ Qh5 Qpp QqW Qh6 Qjd QaqF QkB Qhr Qgy Qky QZH Qaf6 Qasz QabB QasA Qary.
Import QfU.

Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai QaL Qan QbX QaV Qay QaB QvU Qa5 QbA Qi4 QcI QcU Qbh QcK Qcl QAd Qba6 QaH QaP QdE QCc QMi Q36.
Import Qaf Qc8 Qea Qab0 QcL QNl.
Import Basic HostMemory.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP QOX QVW Qvz QFz QaCv.
Import Qa9z Qbbi.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qaqo.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qay Qbq Qbc QIq.
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f QaoL QasM Q2S.
Import QaZ QJP.
Import QbU QaY QalL QaL QlU.

Import Qbg QUT Qae6 Q5f Qaek QQo QrX Qsc QFz Qvz.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY.
Import QVG.
Import Qbj.
Import Qan QnM QaG Qbc Qe6 Qme QaD Qgh QgV Qcx QbR.
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QFl QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QwE QaL QlU Qcl QTm QFO QJU Qoq Qfu QaB QaZ QbwI Qce QTZ QRD.
Import Qbew QaoL QbNf.

Import QbTo QbI6 Qi4 QwW.
Import Qblk Qbbi.

Import Qbqm QbNe Qaqo Qbtn Qb5I.

 

Import QcIZ QVK Q5f QTd QJP QFO.
Import QaO QaF QgT.
Import QTm Qhi.
Local Opaque source_work.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables (rcs:word 64)(j:N).
Variables (raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(before_writes bo rcs j).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation prefix_writes:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Hypothesis Free:free_regions O item bs arr tx msg prefix_writes.
Hypothesis Facts:rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\(outside prefix_writes a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\outside prefix_writes a.
Lemma raw_push_vector (s u:S) q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->reached raw_log_loop s q u ->raw_push_mark q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot u bo 40 l /\vector_storage_frame u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(reach_first _ _ _ _ Next)as[(_ & <-)|(q1 & v1 & E1 & N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site raw_push_mark outside_transaction q1=true).
{ unfold raw_log_row in E1;inversion E1;subst;[eapply excluded_body;[exact Closed|exact(proj1 M:code(dec_clock s)=guest_table)|eassumption|reflexivity]|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 M:code(dec_clock s)=guest_table)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ lazymatch goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
destruct(raw_log_row_separated(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New & Kept);
refine(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ Run);exact Bo0
|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold gas_cell in *;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+ exfalso;lazymatch goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(no_continue_checked raw_log_row eq_refl _ _ H)end.
Qed.
Lemma get_raw z hp u:Inv0 z ->reached receipt_prefix caller receipt_rows z ->heap_ptr_at z hp ->
reached receipt_rows z raw_log_row u ->
exists Q:footprint,Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ leaf_table_slot u bo 40 raw /\ vector_storage_frame u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_ & No).
destruct(reach_first _ _ _ _ Inside)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(excluded_reach _ _ (proj1 raw_push_closed) _ _ _ _(child_code _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }

pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
pose proof Pz as((RM & _) & _);destruct RM as(hq & old & fresh & warm & Hq & Al & Lim & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached receipt_prefix caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(fixed_name receipt_prefix p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite frame_slot_offset;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,prefix_writes b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:prefix_writes raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:prefix_writes rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:prefix_writes stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:prefix_writes sd(8*sc))by(right;right;right;split;reflexivity).
destruct(list_at O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold segment_apart in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(Qa9z.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(Qa9z.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).

Lemma row_at u:reached receipt_prefix caller raw_log_row u ->
exists Q:footprint,Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ leaf_table_slot u bo 40 raw /\ vector_storage_frame u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(enclosing_on_spine_sound raw_loop_parent raw_push_mark outside_transaction (proj1 raw_push_closed) _ _ (proj1 raw_loop_receipt_path) caller u raw_log_row(proj1 Mc)At eq_refl)as(z & Path & Inside).
pose proof Storage as St.
pose proof(early_free O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr & _ & Early0 & _).
assert(B:Before z).
{ refine(spine_path before_locals before_leaf raw_loop_parent before_effect receipt_prefix caller Before(proj1 Mc)
(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(before_leaves O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0)
(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)
receipt_prefix receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }

destruct St as(_ & Fre & _ & Rows & _).
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp & H & _).
exact(get_raw O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B (cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End QdLG.

Module Qcsi.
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

Import QEV QaO QaF Qga Qax Qdy Qce QaiK QUc QWx QbB QGE QSw Qa0 Qbm Qail Q9j Qcj QcV Qb4 Qqu QtO QEO QmF QdW QkP QH7 QQt QHa QMj QbI QdH Qbx Q0f Qcy QF3 QSo QSN Qe9 Qcr QcF Qib Qcz Qv5 QqL Qkk QaS Qcv QuB QeT Qaq QT2 QmD QzO QoP Qh1 Qc7 QeA Qyr QTW Qsm QbZ Qsp QlZ Qp3 QcC QtA Qdi Qi8 Qrj QLg Qku Qa2 QaD QaX QXc Qph QeC Qjp Qtr QhZ QTj QKG QzH QaA Qub Q7h Que Qeu Qo3 Qkp Q7P Qmd Qs0 Qby Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qgo Qik Qsh Qrz QlW Qoh Q74 QQ2 QPe QbF QuK Qkv QDj QbJ Q9i Qb1 Qfm QBV QAq Qxw QvI QpN QQR Q8l QKl QnA QRz QNy QOw QaAd Qa0t Q1o QaUw QaY9 Qqq Qmx Qa0s QaHc Qat Qcc QaG QbP QaC QfY QeZ Qdg QcD Qba QaI Qbs Qch Qjc Qf0 QbN Qgc QfE QbY Qeo QG2 QagA QaM QjK QiQ Qih QeY Qb7 Qbu Qbp Quk QeX QbC Qbo QbG Qao QhT Qalx Qtq QFl Qpd QaGk QaWX QLX QkI Qaqd QoI QwE Qa0B QJU QaLT Qfu Qaj QIZ QawE QaPP QaNb Qajy Qaq9 QdK QpG QbS ProtectedGlobal QazA QwP Qbt QxM Qa1G QaF7 Qo0 QVz Qyt QTi QjE Qh2 QjC QS2 QajV QaWp QaRa QkL QbK QbW Qdh Q2y QcA QkG QhR Q4k Qu2 Q33 Qb6 QY Qah QZM Qap QaU QcZ Qto Qp6 QNg Qab QjV Qde QFD QFu Qam Qad QsX QcJ Qcb QX9 QTM QeF Qcd Qbb Qbr Qkj QkX QZS Qhe QhY QjM QdV Qau Q6b Q5W Qdn QmJ QhW QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN QgW Qae Qpq Q4o Qag Qiq QEY Qac QVG Qbj Qbq Qbc QIq Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f Q2S QbU QaY QalL QlU Qaek Qiz Qhu QV5 QaQ Qh5 Qpp QqW Qh6 Qjd QaqF QkB Qhr Qgy Qky QZH Qaf6 Qasz QabB QasA Qary.
Import QfU.

Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai QaL Qan QbX QaV Qay QaB QvU Qa5 QbA Qi4 QcI QcU Qbh QcK Qcl QAd Qba6 QaH QaP QdE QCc QMi Q36.
Import Qaf Qc8 Qea Qab0 QcL QNl.
Import Basic HostMemory.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP QOX QVW Qvz QFz QaCv.
Import Qa9z Qbbi.
Import Qc3H.
Import Qblk QwW Q2S QbTo QbI6 QcfN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdLG QcIZ QJP QTd QaXi Qi4.
Import QaO QaF QgT.
Import QQo QKq Qbu QvU QlU.
Import QIq Qay QaG QaD QFO.
Definition full_logs:=match enclosing_on_spine raw_loop_parent raw_push_mark not_transaction message_continuation with Some p=>p|None=>panLang.Skip end.
Definition log_rest:=match full_logs with Seq _ q=>q|_=>panLang.Skip end.
Example log_sites:enclosing_on_spine raw_loop_parent raw_push_mark not_transaction message_continuation=Some full_logs /\
spine_clear tx_merge_marker raw_loop_parent message_continuation=true /\
full_logs=Seq raw_log_loop log_rest /\excludes_site raw_push_mark not_transaction log_rest=true /\
forallb(excluded_entry raw_push_mark not_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message raw_push_mark(fst(snd(snd item))))(functions guestAst)=true /\
owned after_message raw_push_mark QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:guest_sites after_message QG.entry_call=[message_continuation].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start raw_log_row u ->
exists caller,reached QG.entry_call start message_continuation caller /\reached message_continuation caller raw_log_row u.
Proof.
intros M At;destruct(owner_between after_message raw_push_mark(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At (eq_refl:raw_push_mark raw_log_row=true))as(o & x & O & Ro & Inside).
pose proof(reached_selected after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.

Lemma row_before(caller u:S):mapped caller ->reached message_continuation caller raw_log_row u ->reached receipt_prefix caller raw_log_row u.
Proof.
intros M A;destruct log_sites as(L & Clear & B & Off & Cl).
destruct(enclosing_on_spine_sound raw_loop_parent raw_push_mark not_transaction Cl _ _ L caller u raw_log_row(proj1 M)A eq_refl)as(w & Path & Inside).
pose proof(path_before tx_merge_marker raw_loop_parent _ w _ caller Path Clear eq_refl)as P1.
apply (reached_trans _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark tx_merge_marker].
destruct(reach_first _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply reached_trans;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(excluded_reach _ _ Cl log_rest x raw_log_row u (child_code _ _ _ _ (path_code _ _ (proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path)) Edge) Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem raw_vector_at input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->
unpaired_releases_from QG.entry_call start (lower+1) ->saved_pair_words QG.entry_call start (lower+1) ->
message_packets start lower ->
forall u,reached QG.entry_call start raw_log_row u ->exists bo raw (Q:footprint),
Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ leaf_table_slot u bo 40 raw /\ vector_storage_frame u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller & At & Inside).
destruct(continuation_origin start caller M At)as(site & ls & ret & out & Rs & Enter & Run & Eq).
assert(In0:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:has_word caller(strlit "out")out)by(rewrite Eq;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & o & del &
World & Layout & Storage & Pk & _ & _) & _ & _).
rewrite <-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k (lower+1)caller
D M Base At U P World Layout Storage Pk _ u (row_before caller u (path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem raw_vector_budget:covered_budget raw_log_loop append_limit.
Proof.
refine(covered_budget_late 14 _ _ _).
- refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts covered_histories))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) Late.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(raw_vector_at input ctxt s0 k 0 D (fun p s r t A E=>late_exit 14 s0 k p s r t Late A E)
U1 P1(message_packets_hold input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold raw_log_loop in J;rewrite source_work_unfold in J;cbn [work_layer]in J;unfold enters_loop in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;
try solve[injection J as <-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as <-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as <-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V (dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(priced_raw_loop s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End Qcsi.

Module Qb7h.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE QbY QbA.
Import QaFi.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qay Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7C Qdb Qa1k.
Import QMQ QU QaRi QbNU QaS Qd2 Qn2 QbtL QaR5.
Import QbJc Qc3Z QbZl Qc30 Qcq5 Qa6z Qc34 QaL.
Import QbeN QbN6 Qawa Qavp.
Definition marked_writer p f:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call (set_clock k s0)p s ->
forall q x args b ls rt,lreach p s q x ->calls_here q f args ->QJ.entry_call x f args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x))).
Theorem marked_sender_edit flag:marked_writer tx_body (edit_f flag).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k ((D & M0 & Sites0 & _) & Facts & Meter & _) en Root q e args b ls rt L H E t R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as(((Res & _) & _) & _).
destruct(sender_guard_at input ctxt s0 (k+1) 0 (more_clock 1 en) D U1 P1 Res (more_reached 1 _ _ _ _ Root) ltac:(change(1<=clock en+1);lia))
as(first & bo & arr & pl & rows & n & bs & ws & Init & Body & Input & Mf & Output & Low & Sponge & Bo & Arr & Code & _).
destruct(sender_spine flag en e q args L H)as(mid & tail & Fresh & -> & Way).
pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L) H E)as Call.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M0 (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Call R)) _ rr tt w Run NT Work)|vm_compute;discriminate].
pose proof(more_reached 1 _ _ _ _ R)as Raised.
assert(Ne:clock e<>0)by(destruct E as(? & _ & _ & T);exact T).
assert(Above:reached b(set_locals ls(dec_clock(more_clock 1 e)))clear_storage(more_clock 1 t))by(rewrite more_dec by exact Ne;exact Raised).
exact(guarded_sender_empty flag tail b ls rt (more_clock 1 t) input ctxt s0 (k+1) first (more_clock 1 en) (more_clock 1 mid) (more_clock 1 e) 1 bs pl rows n bo arr ws
D U1 P1 Init (fun u v r Ru Run Tv G=>Body u v r Ru Run ltac:(lia) G) Input
(more_reached 1 _ _ _ _ Root) (more_evaluate 1 _ _ _ _ Fresh ltac:(discriminate))
(spare_path _ _ _ _ _ Way) ltac:(change(1<=clock e+1);lia) Mf Output Low Sponge Bo Arr Code (more_entry 1 _ _ _ _ _ _ E) Above ltac:(change(1<=clock t+1);lia)).
Qed.
End Qb7h.

Module QdLH.
Import Qaqn QaGo QTR QgL QaoZ.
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
Import Qk6 QjH Qatx Qatk QWh Qahp Qave QauR Qu2 QR4 Qjm QxX Qdc QTY QEY QfL Qas QT Qym QU QalT Qap QaU Qak QIl QQ QcZ Qto Qp6 Qab Qai QJ Qde Qac Qag Qaqm Qatz Qv9 Qsq QGx Qpq Qaa QN Qam Qhr QG Qaz.
Import QaDv Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwt Qbr QaV Qaf.
Open Scope N_scope.
Import QH2 QzE Qar.
Import QJ QFK QGe QeL QdO Qapy Qaad Qawx QPp.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbG Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qei QaBv QayP QaPE QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Qajq Qblr Qa9D QbiG Q0d Q3C Qa5 Qde Qi4.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbJe QaQl Qbn1 Qbn0 Qa5f Q5Y.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Import Q8q Q75 Qb6E QbNW QbJg QbJf QXi QW3 Qa9 Qaek QaaM Qaa4 QbEG Qbls Q36.
Import lemmas.

Import Qan Q9n QbU Qap QJX Qag.
Import Qav.

Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE.
Import QaFi.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Import words.
Import Qhb Qa1k.
Import Qblp Qblq QaRi QbeN Qa6z Qco.
Import finite_map.
Import Q36 QaQ Qbbi Qblk Qa5 QU.
Import QbTv Qa2s QaG3 QqC QY Qac.
Import words.

Import QcfV Qaqr QbZn Qa7.
Import Qcrb QbZo.
Import QcIR Qbls QcfU QbEG Qcq8 Qauq QaCv.
Import QcIS Qb7h.
Import QcIQ Qavp.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list (stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start message_continuation caller.
Hypothesis Work:witness_cache_after_workspaces start ws.
Variables (be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv (u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached receipt_prefix caller q x ->lreach message_continuation caller q x ->CreditInv x ->
calls_here q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\at_prefix start caller credit en /\mapped en /\amount_shaped en /\
exists key,has_word en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex (Inv & Live) Here Good En u.
destruct(Q8q.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x (strlit "create_ether") args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex))Here En)as At.
pose proof(path_code _ _ (proj1 mapped0) _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex)))as C.
destruct(settlement_shape input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma credit_first (x y:S):reached receipt_prefix caller sender_credit x ->lreach message_continuation caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QJX.sender_operand;credit_amount "gra"]).
destruct(plain_call_exit (strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:calls_here sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout (proj1 Work) start caller mapped0 (declaration_base _ _ _ D) Rc Scratch
(fun u a rv w R Qu Au Ku E=>packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E (N.le_0_l _) Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x (strlit "create_ether") args credit ls rt v t eq_refl Here A (proj1 Inv) En Ev).
- pose proof(paid_return create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High credit_returns_commit input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem marked_credit_body q x args b ls rt:Pk caller ->L caller ->lreach message_continuation caller q x ->
calls_here q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc (I & J);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args (path_code _ _ (proj1 mapped0) _ _ Rc)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live) Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(QcIQ.paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Theorem credit_ready_work:ready_work false.
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & Facts) caller Rc
(out & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & outer & src & Addr &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out0 & del &
Work & Layout & Storage & Q & _) & Top & Own & Live) q x args b ls rt Lex Here En.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
pose proof(proj2(proj1 Layout))as High.
refine(marked_credit_body O ws item bs pl rows n bo arr tx log buf msg fence first Layout (w2n out+96) outer src
ltac:(lia) ltac:(lia) input ctxt s0 k caller D U P Rc Work be0 rcs skey fee j (proj1(proj2(proj2 Storage))) _ (proj1 Storage)
q x args b ls rt Q Live Lex Here En).
intros a len I;exact(proj1(proj2 Storage)a len(or_introl I)).
Qed.
Theorem marked_credit:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) tx_body en ->
forall q e args b ls rt,lreach tx_body en q e ->calls_here q(settlement_name false)args ->
QJ.entry_call e(settlement_name false)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(covered_map _ _ _ (covered_both _ _ joint_returns(covered_more 13 _ credit_ready_work))).
intros input ctxt s0 k (Joint & W) en R q e args b ls rt L H E.
destruct(settlement_origin false en e q args L H)as(site & body & ps & sh & val & u & Path & Call & Run & Sh & Shape & Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)message_continuation caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W (more_clock 13 caller)(more_reached 13 _ _ _ _ Rc)(raise_ready _ _ (Joint caller Rc))
q (raised 13 e)args b ls rt(lreach_more 13 _ _ _ _ Tail)H(raised_call 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs & _ & _ & Tick);rewrite(raised_entry 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step (raised 13 y)(raised_reached 13 _ _ _ _ Ry)r(raised 13 t)n(raised_run 13 _ _ _ _ Ev N)N _).
rewrite raised_work;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End QdLH.

Module QdLI.
 
Import QcA Qh6.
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
Import Q8H QbP QjH QaCf Qas QY QT QU Qaee Qd9 QI4 Qayy QajX Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacb QlQ QJ QaQ4 QaYm Qv9 QLb QaE7 Qaq9 Qsq QX8 QyK QgM Qaa QN Qhr QG Qaz Qdp.
Import QNj.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH2 QzE.
Import Qbgo QpY.
Import QbJd Qajq QaQl QPp Qa5f Qa9 Qbb Qan.
Lemma nonce_locals ls rt (key:word 64):
lookup_code guest_table (strlit "increment_nonce") [ValWord key]=Some(function_body guestFn_increment_nonce,(ls,rt)) ->
FLOOKUP ls (strlit "amount")=None /\ FLOOKUP ls (strlit "h")=None.
Proof.
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_ && _)%bool;[|discriminate].
intros [= <- <-];split;vm_compute;reflexivity.
Qed.
Import Qavp Qack.
Theorem priced_creation_nonce stamp input ctxt initial k (entry marked:S) q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st creation_body entry ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
lreach creation_body entry q marked ->calls_here q(strlit "increment_nonce")args ->
QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->
pinned_bundle stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Init) Route)as M.
destruct(nonce_prefix _ _ _ _ _ _ _ M Msg Storage Path Here)as(z & AtZ & Execute & AtMark & -> & Data & Dom & Byte & Named).
clear Path Here.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:pinned_bundle stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(pinned_operand stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (argv & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(creation_mark_bundle stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D (reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ Route V))). }
exact(MarkBuilderWalkWriter.attempt_writer_destroys stamp nonce_rest account_reach (fun _=>false) MarkBuilderWalkAccounts.nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))
X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Amount Tu Arg (or_intror Ku) J Sponge (fun _ _ _=>N.le_0_l _)
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QdLI.

Module QdLJ.
 
Import QcA Qh6.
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
Import Q8H QbP QjH QaCf Qas QY QT QU Qaee Qd9 QI4 Qayy QajX Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacb QlQ QJ QaQ4 QaYm Qv9 QLb QaE7 Qaq9 Qsq QX8 QyK QgM Qaa QN Qhr QG Qaz Qdp.
Import QNj.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH2 QzE.
Import Qbgo QpY.
Import QbJd Qajq QaQl QPp Qa5f Qa9.
Import QbTt QaRi QbEF QbNV Qaop QrX Qsc Qvz QFz QOX Qfb QCc Qdk Qai QdE Qav Qa0 QbJ Qbb Qan.
Import Qb7h QdLI.
Theorem covered_creation_nonce:marked_writer creation_body (strlit "increment_nonce").
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ (covered_more 3 _ covered_facts)(covered_more 3 _ covered_histories)))).
intros input ctxt s0 k ((D & M0 & Sites0 & _) & Facts & Meter & _) c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+3) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).
destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & _).
destruct(creation_entry_reached input ctxt s0 (k+3) 1 (more_clock 3 c) D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (more_reached 3 _ _ _ _ Root))
as(sc & bo & arr & pl & rows & n & bs & ws & msg & tx & log & buf & dir & floor & fence & first & packet & stop & base & Entry).
destruct Entry as(_ & Sp & Pl & _ & (BL & Lb & Ba & Atx & _) & _ & Key & _ & _ & _ & Msg & Seed & Links & _ & (ws0 & kb & X & Old) & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws0 kb X (more_clock 3 c) Old)as(stamp & Pin).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct(precreate_back _ _ M0 Root)as(m & site & sc0 & els & en & u & ls & sh & val & mid & _ & _ & Rsc & _ & _ & _ & CE & _ & Steps & Pick & _ & _ & _ & _ & _ & DC & _).
destruct(wrapper_after_attempt_init _ _ (proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Pick) DC)))as Route.
assert(LX:w2n log+journal_bytes<=w2n tx)by lia.
exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st
D U0 P0 Init Route Msg (creation_journal_seed_frame (more_clock 3 c) c _ _ _ _ _ _ _ eq_refl Seed) (caller_table_links_data (more_clock 3 c) c eq_refl eq_refl eq_refl Links) BL ltac:(lia) ltac:(lia) ltac:(lia) L H E (pinned_frame stamp (more_clock 3 c) c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin) e R).
Qed.
End QdLJ.

Module QdLK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE QbY QbA.
Import QaFi.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qay Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7C Qdb Qa1k.
Import QMQ QU QaRi QbNU QaS Qd2 Qn2 QbtL QaR5.
Import QbJc QbEF Qcv QauX QlQ Qaad Qag QaD Qcf QY.
Local Abbreviation creation:=(function_body guestFn_process_create_message).
Lemma creation_direct_memory (c x:S) q args:mapped c ->
lreach creation c q x ->calls_here q(strlit "destroy_storage")args ->
memory_globals x=memory_globals c.
Proof.
intros M L H.
cbv [function_body guestFn_process_create_message body] in L.
destruct(QlQ.lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & u & E & Run & _ & _ & Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(Qaqq.named_body c _ _ b ls rt snapshot_body M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QauX.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v & _ & _ & Tail).
destruct(QauX.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z & _ & Later)].
- destruct(QauX.lreach_plain _ _ _ _ _ First)as(_ & ->).
exact(depth_snapshot_memory _ _ _ Run).
- pose proof(QauX.mentions_site _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Import Qb7h QbN6.
Theorem direct_creation_destroy:marked_writer creation (strlit "destroy_storage").
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts covered_creation_empty)).
intros input ctxt s0 k ((M & _) & Empty) c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(lreach_reached _ _ _ _ L)as Lex.
pose proof(path_code _ _ (proj1 Mc) _ _ Lex)as Cx.
destruct(destroy_binds x args b ls rt Cx E)as(-> & _).
destruct(destroy_entry_only(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_ & ->).
pose proof(reached_trans _ _ _ _ _ _ R(QdO.entry_reached _ _ _ _ _ _ _ _ _ Lex H E))as Site.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M Site _ rr tt w Run NT Work)|vm_compute;discriminate].
destruct(Empty c R)as(tx & tab & Ts & (Access & Slot) & Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ leaf_table_slot x tx 32 tab /\root_known_empty x tab).
unfold leaf_table_slot,root_known_empty,gas_cell;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdLK.

Module QdLL.
Import QTR QgL.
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
Import Qaw QiF QbH QFS QagH Qdc QmN Q89 QaCO Qavf Qas QY QT QU QnM QaE QbU QQ Qab QJ QaY Qac Qv9 QwX Qbwu QaOk QabX Qsq Qhu Qaa QaH QN Qam QDH Qbk Qdp.
Import QH2 QzE Qar QVj QcA Qh6.
Import words alignment.

Import Qayu QW1 Qcj Ql7 QaEr QbQ Qaf QsH Qac Qbx QaDl QDH Qad QasW Qau.
Import Qac3 QgL.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import QaOl QbsZ Qbs0 Qbs1 Qbs2 QaOk Qsq QEY Qas Qde Qai QaE Qik Qa7.
Import SourceAllocation.
Import SourceSemantics.
Import Qak Qah QaVM Qapy Qbr QGe QFK QaV Qay Qaad QaCO Qbb QLb.
Import Qhr.
Import Qjm.
Import QdO.
Import QKA.
Import QPp QaBv QaQl QaXj.
Import QTR QgL.
Import Qdc QEU Qbo9 Qas QY QT QU QZ QaxT QaE QQ Qye QJ QwX Qsq QX8 QN Qbk Qdp Qae.
Import QH2 QzE Qar QVj QcA Qh6.
Import QbhQ Qacz QagH QeL QaY Qrx Qa4 QbC Qa9 Qan Qc1 QaK Qaq QaOk.
Import QayP QaOx QbnZ Qbt3 Qb6B Qb6C.
Import QcfS Qa5f QcHn Qcq6 QcHo QbZm QcHp QaoI Qajq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation setter:=(function_body guestFn_set_code).
Import QbTu QPp QaE7 Qajm QKn.
Example direct_finish_closed:excludes_site destroy_mark finish_allowed create_body=true.
Proof. vm_compute;reflexivity. Qed.
Import Qavp Qblv.
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem root_finish_destroys input ctxt s0 k dd lower (en:S) child bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start initialized_attempt_tail dd ->reached initialized_attempt_tail dd create_body en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->creation_journal_names en log ->
has_word en(strlit "child")child /\ has_word en(strlit "msg")msg ->active_child en child ->frame_record child ->caller_table_links en ->
install_key bs msg tx fence first en ->creation_placement en msg ->
late_run lower create_body en ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
cheap_destroys create_body en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn (Hc & Hm) A Fr Links Saved Placement Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(cheap_through finish_names finish_allowed create_body en(proj1 finish_closed)direct_finish_closed(proj1 Me)_).
intros f c x args b ls rt N Ac Here En.
unfold finish_names,named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.

pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & Gap & Fits & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(create_tail_reached en x c args child msg Me A Hc Hm Ac Here)as(len & cc & V1 & V2 & Narg & Small & Size & Msg1 & _ & Fee).
pose proof(path_mapped _ _ _ _ Me V1)as Mcc.
assert(Hcc:heap_ptr_at cc hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> & Code & Len & Bound & Heap & Gl & (m0 & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as <-.
set(x0:=set_locals ls(dec_clock x))in *.
assert(At:reached create_body en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(fee_then_install en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(install_high en cc x0 child _ Fee Gl High)as(Safe & Wd).
assert(Pass:preserves_reservations en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(reserved_tables_across_fresh_region en x0 bs tx msg fence first _ _ Q0 Q0
(fun _ _ I=>or_introl I) Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct Saved as(key0 & wide & Slot & Tables & Query).
destruct(Placement key0 Slot)as(Ak & Lk).
pose proof(owned_created_key en bs tx msg fence first wide key0 Tables Ak Lk Query)as Held.
assert(MsgSame:gas_cell x0 msg 32=gas_cell en msg 32).
{ destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].


unfold gas_cell;apply W0;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(bundle_heap_frame cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(payment_runtime_frame en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:creation_journal_names x0 log)by exact(creation_journal_reached create_body en _ x0 log (proj1 Me) ltac:(split;reflexivity) At Jn).

refine(MarkAccessAny.set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X
D Base U P Rd (reached_trans _ _ _ _ _ _ Rf At) BL LT Work Jx (created_key_keep en x0 bs tx msg fence first key Pass Held) Code Len Addr Lx (late_reached _ _ _ _ _ Late At) Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdLL.

Module QdLM.
 
Import QcA Qh6.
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
Import Q8H QbP QjH QaCf Qas QY QT QU Qaee Qd9 QI4 Qayy QajX Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacb QlQ QJ QaQ4 QaYm Qv9 QLb QaE7 Qaq9 Qsq QX8 QyK QgM Qaa QN Qhr QG Qaz Qdp.
Import QNj.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH2.
Import Qbgo QpY.
Import QbJd Qajq QaQl QPp Qa5f Qa9.
Import QbTt QaRi QbEF QbNV Qaop QrX Qsc Qvz QFz QOX Qfb QCc Qdk Qai QdE Qav Qa0 QbJ Qbb Qan.
Import QbTu Qb6D Qcq7 QbtR QaT3 Qabh Qbw2 QzE QKn Qck Qac Qah Qde QjM QcJ QcH QhY Qiu ProtectedGlobal QY Qaq QdO QaK Qiq Qaqq.
Local Abbreviation finish:=(function_body guestFn_create_finish).
Lemma bind_child_finish (s:S) ls rt child msg:
code s=guest_table ->has_word s(strlit "child")child ->has_word s(strlit "msg")msg ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]finish ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch Ms (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch,Ms in V;injection V as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <-;reflexivity|discriminate L].
Qed.
Import Qavp QdLL.
Theorem priced_root_deposit input ctxt s0 k d (s x:S) q args b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start initialized_attempt_tail d ->
reached initialized_attempt_tail d creation_child_tail s ->
lreach creation_child_tail s q x ->calls_here q(strlit "create_finish")args ->
QJ.entry_call x(strlit "create_finish")args b ls rt ->
finish_inputs (more_clock 2 s) ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros D start U P Init Path L H E (child & msg & bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & wide &
Ch & Ms & Fr & Geo & J & Owned & Room & Data & Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Init Path))as Map.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(QbtR.finish_tail s child msg Map Ch Ms q x args Visit H)as(-> & Cu & Mu & Ex).
pose proof(path_mapped _ _ _ _ Map Visit)as Mx.
pose proof(Qaqq.named_body x _ _ b ls rt finish Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Path(QdO.entry_reached _ _ _ _ _ _ _ _ _ Visit H E))as Route.
assert(Act:active_child en child).
{ change(active_child(state_frame x)child);rewrite Ex;unfold active_child.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord child)s))(strlit "ev")=Some(ValWord child)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Je:creation_journal_names en log).
{ pose proof(creation_journal_reached creation_child_tail s finish en log (proj1 Map) ltac:(vm_compute;split;reflexivity) (QdO.entry_reached _ _ _ _ _ _ _ _ _ Visit H E) J)as Je;exact Je. }
destruct(finish_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide (more_clock 2 s) en child Map Geo Owned Room Ex Data)
as((Links & world & kb & X & Old) & _ & Key).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first world kb X en Old)as(stamp & Pin).
pose proof Old as(_ & item & address & L0 & (_ & (hp & _ & _ & _ & _ & (Ws & _)) & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ en C (proj2 ws_pointer_after_init) Route))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k d D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Geo as(BL & Lb & Ba & Atx & _).
refine(root_finish_destroys stamp input ctxt s0 k d 0 en child bs pl rows n bo arr tx log buf msg fence first world kb X
D (declaration_base _ _ _ D) U P Init Route BL ltac:(lia) Work Je
(conj(bind_child_finish x _ _ _ _ (proj1 Mx) Cu Mu E)(finish_bound_message x _ _ _ _ _ (proj1 Mx) Cu Mu E)) Act Fr Links Key _ (fun _ _ _=>N.le_0_l _) Pin).
exact(creation_placement_keep (more_clock 2 s) en msg ltac:(unfold gas_cell;now rewrite(f_equal (@memory _ _) Ex:memory en=memory s)) Place).
Qed.
End QdLM.

Module QdLN.
 
Import QcA Qh6.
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
Import Q8H QbP QjH QaCf Qas QY QT QU Qaee Qd9 QI4 Qayy QajX Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacb QlQ QJ QaQ4 QaYm Qv9 QLb QaE7 Qaq9 Qsq QX8 QyK QgM Qaa QN Qhr QG Qaz Qdp.
Import QNj.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH2 QzE.
Import Qbgo QpY.
Import QbJd Qajq QaQl QPp Qa5f Qa9.
Import QbTt QaRi QbEF QbNV Qaop QrX Qsc Qvz QFz QOX Qfb QCc Qdk Qai QdE Qav Qa0 QbJ Qbb Qan.
Import Qc33 Qb6D QbTu Qa6z QaSn.
Import Qb7h QdLM.
Theorem covered_creation_finish:marked_writer creation_body(strlit "create_finish").
Proof.
unfold marked_writer.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k ((D & M0 & Sites0 & _) & Facts & Meter & _) c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct(precreate_back _ _ M0 Root)as(m & site & sc0 & els & en & u & ls & sh & val & mid & _ & _ & Rsc & _ & _ & _ & CE & _ & Steps & Pick & _ & _ & _ & _ & _ & DC & _).
destruct(wrapper_after_attempt_init _ _ (proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Pick) DC)))as Route.
destruct(tail_location c x q args L H)as(post & FromC & InTail).
pose proof(reached_trans _ _ _ _ _ _ Root FromC)as Visit.
pose proof(metered_finish_inputs input ctxt s0 (k+2) 0 (more_clock 2 post) D Meter U1 P1 (more_reached 2 _ _ _ _ Visit)
ltac:(change(2<=clock post+2);lia))as Data.
exact(priced_root_deposit input ctxt s0 k st post x q args b ll rt D U0 P0 Init (reached_trans _ _ _ _ _ _ Route FromC) InTail H E Data e R).
Qed.
Local Abbreviation tx:=(function_body guestFn_process_transaction).
End QdLN.

Module QcI0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE QbY QbA.
Import QaFi.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qay Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7C Qdb Qa1k.
Import QaRi Qavp Qawa Qajp Qaua.
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Definition outside_price (start:S) p (s:S):=cheap_destroys p s.
Definition outside_body (start:S) p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Lemma marked_driver:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)driver).
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_facts all_marked)).
intros input ctxt s0 k ((M & _) & A) s Root e Way.
destruct(driver_path _ _ _ _ Root Way)as[E|[E|[E|[E|(h & H & R)]]]];try discriminate E.
intros r t n Ev NT W;exact(A h H e r t n R (path_mapped _ _ _ _ (path_mapped _ _ _ _ M H) R) Ev NT W).
Qed.
Definition route_price (start:S) p (s:S) f:=forall q x args b ls rt,
lreach p s q x ->calls_here q f args ->QJ.entry_call x f args b ls rt ->
outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:destroy_mark clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names: mapped s ->routes p names=true ->
(forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(first_called_scope _ _ _ _ Visit)as[L|(q & x & f & args & b & ls & rt & L & H & E & Rest)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(excluded_body _ _ harmless_closed x f args b ls rt C E A)as Ex.
pose proof(excluded_reach _ _ harmless_closed b (set_locals ls(dec_clock x)) _ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:
mapped start ->reached QG.entry_call start p s ->
(exists ps sh,FLOOKUP guest_table f=Some(ps,(b,sh))) ->
outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(lreach_reached _ _ _ _ L))as A.
pose proof(Qaqq.named_body x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _ (QdO.entry_reached _ _ _ _ _ _ _ _ _ A H E)).
Qed.


Lemma route_depth0_prepare start:mapped start ->
outside_body start(function_body guestFn_set_delegation) ->
outside_body start(function_body guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_depth0_prepare) s [strlit "set_delegation"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "set_delegation") (function_body guestFn_set_delegation) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_frame_prologue start:mapped start ->
outside_writer start(function_body guestFn_frame_prologue)(strlit "move_ether") ->
outside_body start(function_body guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_prologue) s [strlit "move_ether"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->
outside_body start(function_body guestFn_frame_prologue) ->
outside_body start(function_body guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_start) s [strlit "frame_prologue"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "frame_prologue") (function_body guestFn_frame_prologue) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_process_message start:mapped start ->outside_body start driver ->
outside_body start(function_body guestFn_frame_start) ->
outside_body start(function_body guestFn_depth0_prepare) ->
outside_body start(function_body guestFn_process_message).
Proof.
intros M Driver H1 H2 s R.
refine(outside_routes start (function_body guestFn_process_message) s [strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "run_frames") (function_body guestFn_run_frames) M R ltac:(vm_compute;do 2 eexists;reflexivity) Driver).
- exact(delegate_body _ _ _ (strlit "frame_start") (function_body guestFn_frame_start) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(delegate_body _ _ _ (strlit "depth0_prepare") (function_body guestFn_depth0_prepare) M R ltac:(vm_compute;do 2 eexists;reflexivity) H2).
Qed.
Lemma route_process_create_message start:mapped start ->
outside_writer start(function_body guestFn_process_create_message)(strlit "create_finish") ->
outside_body start(function_body guestFn_process_message) ->
outside_writer start(function_body guestFn_process_create_message)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_create_message)(strlit "destroy_storage") ->
outside_body start(function_body guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start (function_body guestFn_process_create_message) s [strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->
outside_body start(function_body guestFn_process_create_message) ->
outside_body start(function_body guestFn_process_message) ->
outside_body start(function_body guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start (function_body guestFn_process_message_call) s [strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_create_message") (function_body guestFn_process_create_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
Qed.
Lemma route_process_transaction start:mapped start ->
outside_writer start(function_body guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->
outside_body start(function_body guestFn_process_message_call) ->
outside_writer start(function_body guestFn_process_transaction)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "create_ether") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "set_account_balance") ->
outside_body start(function_body guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start (function_body guestFn_process_transaction) s [strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->
outside_body start(function_body guestFn_process_message_call) ->
outside_body start(function_body guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_process_unchecked_system_transaction) s [strlit "process_message_call"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
End QcI0.

Module QdLO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE QbY QbA.
Import QaFi.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qay Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhb Qa1k.
Import Qblp Qblq QaRi QbeN Qa6z Qco.
Local Abbreviation prologue:=(function_body guestFn_frame_prologue).
Import Qavp QcI0.
Lemma child_price (start s:S):mapped start ->outside_body start driver ->
reached QG.entry_call start start_frame_call s ->
outside_price start start_frame_call s.
Proof.
intros M Driver R e At.
destruct(through_calls _ _ _ (proj1 child_paths) _ _ _ _ (proj1 M) (proj2 child_paths) R ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(Qaqq.named_body x _ args b ls rt driver (path_mapped _ _ _ _ M Ac) En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(Driver _ (QdO.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En) e (reached_trans _ _ _ _ _ _ Inside At)).
Qed.
Definition root_move(start:S):=forall x en,
reached QG.entry_call start process_launch_tail x ->
reached QG.entry_call start prologue en ->
state_frame en=state_frame x ->clock en+2<=clock x ->
route_price start prologue en(strlit "move_ether").
Theorem move_of_root start:mapped start ->outside_body start driver ->root_move start ->outside_writer start prologue(strlit "move_ether").
Proof.
intros M Driver Root en Visit q u args b ls rt L H E e R.
destruct(prologue_start_reached start en (proj1 M) Visit)as(st & At & Eq & T & From).
destruct(frame_start_caller_reached start st (proj1 M) At)as(x & Ex & Tx & [Launch|(Child & Into)]).
- exact(Root x en Launch Visit (eq_trans Eq Ex)ltac:(lia) q u args b ls rt L H E e R).
- pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L) H E)as Call.
exact(child_price start x M Driver Child e (reached_trans _ _ _ _ _ _ Into(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ Call R)))).
Qed.
End QdLO.
