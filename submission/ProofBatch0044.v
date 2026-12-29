From Candidate Require Import ProofBatch0015 ProofBatch0000 ProofBatch0043 ProofBatch0035 ProofBatch0014 ProofBatch0024 ProofBatch0005 ProofBatch0023 ProofBatch0030 ProofBatch0036 ProofBatch0042 ProofBatch0018 ProofBatch0007 ProofBatch0022 ProofBatch0011 ProofBatch0006 ProofBatch0009 ProofBatch0016 ProofBatch0019 ProofBatch0003 ProofBatch0004 ProofBatch0026 ProofBatch0012 ProofBatch0027 ProofBatch0028 ProofBatch0001 ProofBatch0037 ProofBatch0025 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0020 ProofBatch0021 ProofBatch0039 ProofBatch0040 ProofBatch0041 ProofBatch0013 ProofBatch0034 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.

Module QaOZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaa QN QVl QU4 QaeG QaMI Qwj QfE QJ Qao Qaf QaN QG QU QQ Qaw QbL QdH Qwu Qj5 Qjb Qax QacA QbP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YbFB {F}(start en s:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaX en ->Y7 en ->
reached YaX en p s ->Ya3K p=true ->Y7 s.
Proof.
intros M B Root Init At Seen;pose proof(YN _ _(proj1 M)_ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YjPX Ya3K depth_observer_excluded YaX en(clock s+1)C
(eq_trans(YOq _ _ _ _ Root)B)_ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(YuT start M B q u args b ls sh w(Yn _ _ _ _ _ _ Root Visit)_(N.le_0_l _)Enter Word);destruct q;exact Here.
- split;intros ->.
+ destruct no_frame_reset as(Table & H);pose proof(YaT _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ pose proof(YgMb en u q args C Visit Here)as ->.
refine(Ygh9 YaX en u q b ls sh w hp fp sp C(proj2(proj2 depth_release_check))Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st)_ st _ Mark eq_refl eq_refl).
pose proof(YaH _ _ _ _ Mark);lia.
Qed.
End QaOZ.

Module QiN.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QWv QaMH QacV QatU Qaop.
Import QN5 QabH Qmc QVl QaOZ Qdd Qaw.
Import Qajz Qag6 Qj6 QtS Qpp.
Definition Yf0 {F}(en:state 64 F)(addr:word 64):=forall p s,reached YaF en p s ->
Ya3K p=true ->YdS(w2n addr)(globals s) /\ Y7 s.
Lemma YaPJ p f args:YJ p f args ->(f=strlit "compute_jumpdests" \/ f=strlit "decode_account_from_leaf") ->
Ya3K p=true.
Proof. intros Here N;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];destruct N as[->| ->];reflexivity. Qed.
Lemma YbbK {F}(en:state 64 F)addr initial:mapped en ->Yf0 en addr ->
forall site args,YJ site(strlit "compute_jumpdests")args ->
YcC YaF en(Yl7 addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t x(proj1 M)Run). }
destruct(Yaqc s t args b ls rt v M Enter Run)as(len & -> & Len & Fit).
destruct(Ord _ _ At(YaPJ _ _ _ Here(or_introl eq_refl)))as[(fp & sp & Fp & Sp & Range)_].
destruct(Y2X(set_locals ls(dec_clock s))t len fp sp v(proj1 M)Len Fit Fp Sp(proj1 Range)Run)
as(bm & _ & _ & Ext & _ & Keep).
unfold Yl7 in *;rewrite Keep;[exact Prior|right;lia].
Qed.
End QiN.

Module QcTD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import QxI Qou Qj5.
Definition YeXY a f args names:=
if bool_decide(f=Ye0R a)then
(match a with ScratchMark=>YcxO args|FrameMark=>false end) ||
match args with[e]=>YeDJ a e names|_=>false end else true.
Fixpoint record_sources a names(p:prog 64):bool:=match p with
|Seq l r=>record_sources a names l &&record_sources a(Ydwv l names)r
|If _ l r=>record_sources a names l &&record_sources a names r
|While _ b=>record_sources a(Ydwv b names)b
|Dec k _ e b=>record_sources a(Yg8a a k e names)b
|DecCall k _ f args b=>YeXY a f args names &&record_sources a(erase_mark k names)b
|panLang.Call(Some(_,Some(_, (k,b))))f args=>YeXY a f args names &&record_sources a(erase_mark k names)b
|panLang.Call _ f args=>YeXY a f args names
|_=>true end.
Definition YkzX a(d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a[] (fst(snd(snd d))).
Example checked_record_sources a:forallb(YkzX a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma Yc4F {F} a(s:state 64 F)f args b ls sh:
code s=Yi ->QJ.entry_call s f args b ls sh ->record_sources a[]b=true.
Proof.
intros C(vs & V & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof(checked_record_sources a)as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.


Section Records.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Let origin v:=exists p s e,reached root start p s /\Yhmk p e /\Yb8k a e=true /\eval s e=Some v.




End Records.
End QcTD.

Module Qah7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Local Opaque guestAst Yi evaluate.
Import QcTD QjZ QvJ QlA Qou QJD.
Import Qax QbRM.
Import alignment.








Definition YcRf(sp w:word 64):bool :=
(scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).


Lemma Ydwr sp w:YcRf sp w=true <->YU8 sp w.
Proof. unfold YcRf,YU8;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change(2^3)with 8;tauto. Qed.
End Qah7.

Module Qdi8.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qao Qwa.

Lemma YhZt p f args:
complete_pairs p=true ->YJ p f args ->YctE f args=true.
Proof.
destruct p;cbn[YJ];try contradiction;intros Checked[<- <-].
- destruct o as[[dest handler]|];[destruct handler as[[name[key tail]]|]|];
cbn[complete_pairs]in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn[complete_pairs]in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.

Lemma YlfN args:
YctE(strlit "scratch_release")args=true ->
args=[Var Local(strlit "mark")].
Proof.
change((match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true -> args=[Var Local(strlit "mark")]).
destruct args as[|e[|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.

Lemma YlfM args:
YctE(strlit "frame_mem_release")args=false.
Proof. reflexivity. Qed.
End Qdi8.

Module QdC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Local Opaque guestAst Yi evaluate.
Import QcTD QjZ QvJ QlA Qou QJD.
Import Qax QbRM Qaf.
Import alignment.
Import Qah7 QcSS Qlg.
Import extra.
Import Qai QcL Qdi8 QbG.
Definition YbLM {F} tag(s:state 64 F) :=
match Yc30 s(Yabx tag),Yc30 s(YajJ tag)with
|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) && YcRf scratch frame
|_,_=>true
end.
Lemma Yj5w {F} tag(s:state 64 F)scratch frame:
eval s(Yabx tag)=Some(ValWord scratch) ->
eval s(YajJ tag)=Some(ValWord frame) ->
YbLM tag s=true ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ YU8 scratch frame.
Proof.
intros S Fm;unfold YbLM;rewrite(YgMP _ _ _ S),(YgMP _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,Ydwr.
change(2^3)with 8;tauto.
Qed.
Definition Yehv {F} (start:state 64 F):=
forall tag s,reached QG.entry_call start(YahH tag)s ->
YC QG.entry_call start(clock s+1) ->
YB QG.entry_call start(clock s+1) ->
YbLM tag s=true.

Lemma Ya6w {F} root(start:state 64 F)lo hi:
lo<=hi ->YC root start lo ->YB root start lo ->
YC root start hi /\ YB root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.

Lemma Yh0a {F} (start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->Yehv start ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
YC QG.entry_call start lower /\YB QG.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+ intros ->;refine(YuT start M B p s args b ls sh w Site _(N.le_0_l _)Enter W);destruct p;exact Here.
+ pose proof(YhZt _ _ _ Check Here)as Form.
split.
* intros ->;rewrite YlfM in Form;discriminate.
* intros ->;apply YlfN in Form;subst args.
apply(Ygh9 QG.entry_call start s p b ls sh w hp fp sp(proj1 M)eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(YlZ start st(DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1)M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(Ya6w QG.entry_call start(lower+1) (clock s+1)ltac:(lia)Prior Pairs)as[P R].
exact(Yj5w tag s scratch frame S Fm(Checked tag s At P R)).
Qed.
Theorem YhG {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Yehv start ->
YC QG.entry_call start 0 /\YB QG.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->
YC QG.entry_call start lower /\ YB QG.entry_call start lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- split.
+ intros p s f args b ls sh _ At _ _ Low;pose proof(YaH _ _ _ _ At);lia.
+ intros tag s scratch frame At Low;pose proof(YaH _ _ _ _ At);lia.
- destruct(IH(fuel-1)ltac:(lia) (lower+1)ltac:(lia))as[Prior Pairs].
exact(Yh0a start lower M B Sites Prior Pairs). }
apply(R(clock start+1)0);lia.
Qed.
End QdC.

Module QVI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qbw.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).

Theorem YamM(x:prog 64*state 64 F) :
forall t,evaluate x=(target,t) ->
exists label e u,reached(fst x)(snd x)(Raise label e)u /\ label=tag /\eval u e=Some err.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);intros t Run;cbn[fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->
exists label e v,reached p s(Raise label e)v /\label=tag /\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(YLd _ _ _ _ Edge)z Body)as(label & e & v & R & T & E).
exists label,e,v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|auto]. }
clear IH;destruct p.
all:try solve[rewrite evaluate_eqn in Run;discriminate Run].
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[case_evals Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end;discriminate Run].
- destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:Shape;[|discriminate Run].
destruct(evaluate(p,set_locals(locals s |+ (m,v))s))as[r u]eqn:Body.
injection Run as -> _.
eapply(Descend p(set_var m v s));[apply dec_run;[exact V|now apply bool_decide_spec in Shape]|exact Body].
- destruct(OPT_MMAP _ _)as[vs|];[|discriminate Run].
destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| | ]|],(eval s e0);try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- destruct(eval s e)as[[[w]| | ]|],(eval s e0)as[[[x]| | ]|];try discriminate Run.
destruct(mem_store_32 _ _ _ _ _);discriminate Run.
- destruct(eval s e)as[[[w]| | ]|],(eval s e0)as[[[x]| | ]|];try discriminate Run.
destruct(mem_store_byte _ _ _ _ _);discriminate Run.
- destruct(evaluate(p1,s))as[[r|]u]eqn:First.
+ injection Run as -> _;eapply Descend;[apply seq_left_run|exact First].
+ eapply Descend;[exact(seq_right_run _ _ _ _ First)|exact Run].
- destruct(eval s e)as[[[w]| | ]|]eqn:Cond;try discriminate Run.
pose proof(branch_run e p1 p2 s w Cond)as Edge.
destruct(negb _);[eapply Descend;[exact Edge|exact Run]|eapply Descend;[exact Edge|exact Run]].
- destruct(eval s e)as[[[w]| | ]|]eqn:Cond;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|discriminate Run].
assert(Nonzero:w<>n2w 0)by(intro Z;subst;discriminate On).
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|apply N.eqb_neq in Clock].
rewrite ?fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body;[destruct r|];try discriminate Run.
+ eapply(Descend(While e p)u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
+ apply(Descend p(dec_clock s)u).
* exact(while_body_run e p s w Cond Nonzero Clock).
* assert(Result:target=Some(Exception m v))by exact(eq_sym(f_equal fst Run)).
rewrite Result;exact Body.
+ eapply(Descend(While e p)u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
- destruct o as[[dst handler]|].
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
all:destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
all:destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
all:rewrite ?fix_clock_evaluate in Run.
all:assert(Entry:entry_call s m l b ls rt)by(exists vs;auto).
all:destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]u]eqn:Body;[destruct r|];try discriminate Run.
all:try solve[destruct(negb _)in Run;[discriminate Run|destruct dst as[[kind key]|];try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run]].
all:try solve[destruct(negb _)in Run;discriminate Run].
+ destruct handler as[[catch[key h]]|].
* destruct(bool_decide _)eqn:Tag in Run.
-- apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP(eshapes s)catch)as[shape|]eqn:Sh;[|discriminate Run].
destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[Shape Valid];apply bool_decide_spec in Shape.
eapply Descend;[eapply handler_run;eassumption|exact Run].
-- eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
* eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
+ eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock];rewrite ?fix_clock_evaluate in Run.
assert(Entry:entry_call s m0 l b ls rt)by(exists vs;auto).
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]u]eqn:Body;[destruct r|];try discriminate Run.
+ destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,set_var m v(set_locals(locals s)u)))as[r last]eqn:Tail.
injection Run as -> _.
eapply Descend;[eapply continuation_run;eassumption|exact Tail].
+ eapply Descend;[eapply bound_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
- case_evals Run;repeat match type of Run with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- destruct(FLOOKUP _ _)as[shape|];[|discriminate Run].
destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(_ && _)%bool;[|discriminate Run].
injection Run as -> -> _;exists tag,e,s;repeat split;apply reached_root || exact V.
- case_evals Run;destruct(lookup_kvar _ _ _)as[[[previous]| | ]|];try discriminate Run.
unfold sh_mem_load in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- case_evals Run;unfold sh_mem_store in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
Qed.
End Origin.
End QVI.

Module QcTE.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QJ QbB QdH QfD QaQ QlA QbG QaU Qch.

Import panSem panProps.
Import QaK5 QG Qaf QDD QaM QU.
Local Opaque YnZ Y8Y after_open_site preparation evaluate Yi.

Import words.
Import finite_map.
Import asm.
Import Qam.

Definition YhXM:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:Ybo8=If YhXM YcLi panLang.Skip.
Proof. reflexivity. Qed.
Lemma YkSp {F} (s t:state 64 F):
child_run Ybo8 s YcLi t -> s=t /\ Ya s(strlit "perr")(n2w 1).
Proof.
rewrite child_revert_shape;intro Step;inversion Step;subst.
destruct(negb(bool_decide(w=n2w 0)))eqn:On in H4;[|discriminate H4].
split;[reflexivity|].

change((match FLOOKUP(locals t)(strlit "perr")with
|Some(Val(Word a))=>Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0))
|_=>None end)=Some(ValWord w))in H5.
destruct(FLOOKUP(locals t)(strlit "perr"))as[[[a]| | ]|]eqn:A;try discriminate H5.
destruct(bool_decide(a=n2w 1))eqn:Same.
- apply bool_decide_spec in Same;subst a;exact A.
- injection H5 as <-;discriminate On.
Qed.
Theorem Yh1c {F} (start s:state 64 F):
code start=Yi ->reached QG.entry_call start(YahH child_pair)s ->
exists en failed,reached QG.entry_call start YaX en /\
evaluate(YaX,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as(A & B & D & E & _).
destruct(Yks _ _ _ _ _ A C Path eq_refl)as(u1 & P1 & X1).
destruct(Yks _ _ _ _ _ B C P1 eq_refl)as(u2 & P2 & X2).
destruct(Yks _ _ _ _ _ D C P2 eq_refl)as(u3 & P3 & X3).
destruct(Yks _ _ _ _ _ E C P3 eq_refl)as(u4 & P4 & X4).
destruct(YkSp _ _ X2)as[_ Value].
assert(Local:locals u2=locals u3).
{ unfold Ybo8,YjZ in X3;inversion X3;subst;reflexivity. }
unfold Ya in Value;rewrite Local in Value.
assert(Decl:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaX,One)))by(vm_compute;reflexivity).
unfold YI7 in X4;inversion X4;subst.
- match goal with Entry:QJ.entry_call u4 _ _ _ _ _ |- _=>destruct Entry as(vs & Args & Look & _)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P4)Decl Look)as Eq;discriminate Eq.
- cbn[set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:QJ.entry_call u4 _ _ _ _ _ |- _=>pose proof Entry as(vs & Args & Look & Time)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P4)Decl Look)as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End QcTE.

Module Qdi9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qaf QJ Qax QdH Qjb QVI QcTE QbG QlA QG.

Theorem Yirz {F} (s t:state 64 F) :
code s=Yi ->
evaluate(YaX,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(YamM(strlit "EvmErr") (ValWord(n2w 1)) (YaX,s)t Run)
as(label & e & u & At & -> & Value).
pose proof(YaT Ycso YbD3 closed_preparation_members
YaX s(Raise(strlit "EvmErr")e)u C preparation_revert_source_check At)as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false)in Excluded.
destruct e;try discriminate Excluded.
cbn[eval]in Value;injection Value as ->;discriminate Excluded.
Qed.

Theorem Yh1d {F} (start s:state 64 F) :
code start=Yi ->~reached QG.entry_call start(YahH child_pair)s.
Proof.
intros C Path;destruct(Yh1c start s C Path)as(en & failed & At & Run).
exact(Yirz en failed(YN _ _ C _ _ At)Run).
Qed.
End Qdi9.

Module QcB.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Import Qbj QxK Qlg Qadt QbA Qek QQK QEv QEA QbIW QDH Qbq Qcc Q8Z Qbh Qq1 Qbeb.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Import Qbj QxK Qlg Qadt QbA Qek QQK QEv QEA QbIW QDH Qbq Qcc Q8Z Qbh Qq1 Qbeb.
Import Parameters.
Import QA3.
Import Qm0 QbRM QbyB QbB3 QboF Qbd9 Qa6o QbFE Qa88 Qo1 Q2W Qmf Qaf QyF.
Import QcfV Qa3R QbmL.
Import QqN.
Import Qq4 QxK Qwj QjC.
Import QcL.
Import Qdi9 QdC Qai QbG QlA.
Definition Ygw {F} (start:state 64 F):=
forall tag s,tag<>child_pair ->
reached QG.entry_call start(YahH tag)s ->
YC QG.entry_call start(clock s+1) ->
YB QG.entry_call start(clock s+1) ->
YbLM tag s=true.
Lemma YhK {F} (start:state 64 F):
panSem.code start=Yi ->Ygw start ->Yehv start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate)At Prior Saved).
- exact(Live transaction_pair s ltac:(discriminate)At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate)At Prior Saved).
- exfalso;exact(Yh1d start s C At).
Qed.
End QcB.

Module QbyD.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Definition Yeno(q:word 64) (limit:N) : heap_assertion.
Proof.
refine {| cells:=fun a=>a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w;
holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node /\
((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/
(m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit /\
exists slot,m(q+n2w 32)%w=panSem.Word slot /\ w2n slot<16)) |}.
intros m m' Same(node & Value & Shape);exists node.
rewrite(Same _(or_introl eq_refl)),(Same _(or_intror(or_introl eq_refl))),
(Same _(or_intror(or_intror eq_refl)));auto.
Defined.

Local Lemma Ykz1 {F}(s:state 64 F)q tag w:
Ya s YbF q ->memory s(q+n2w 16)%w=panSem.Word tag ->
eval s YavN=Some(ValWord w) ->
w=(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold YavN in G.
set(e:=panLang.Load One(increment YbF(n2w 16)))in G.
cbn[eval]in G;fold e in G.
destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YPb _ _ _ _ _ T Cell R)in G.
cbn[word_cmp ValWord]in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.

Local Lemma YkzU {F}(s:state 64 F)q node slot a:
Ya s YbF q ->Ya s(strlit "fnode")node ->
memory s(q+n2w 32)%w=panSem.Word slot ->eval s YaqN=Some(ValWord a) ->
a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold YaqN in A;cbn[eval extra.OPT_MMAP]in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot)as[v|]eqn:R;[|discriminate].
rewrite(YPb _ _ _ _ _ T Cell R)in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a))in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.

Theorem YkAa {F}(s:state 64 F)q node res fp limit:
Ya s YbF q ->Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->
memory s(q+n2w 8)%w=panSem.Word node ->holds(Yeno q limit)(memory s) ->
limit<=w2n fp ->YfgQ s fp.
Proof.
intros T Nn R Cell(nd & Stored & Cases)Bound;rewrite Cell in Stored;injection Stored as <-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp)as Fit.
destruct Cases as[(Tag & Room)|(Tag & Room & slot & S & Small)];
rewrite(Ykz1 _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite Yq by lia;lia.
- change(forall a,eval s YaqN=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(YkzU _ _ _ _ _ T Nn S A),Yq by lia;lia.
Qed.
End QbyD.

Module QqX.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD Qa7 QCF.
Definition YbML {F}(s:state 64 F) (extension:bool)limit :=
exists node,Ya s(strlit "node")node /\
if extension then w2n node+56<=limit /\ exists seg len,
Ya s(strlit "seg")seg /\ Ya s(strlit "sl")len
else w2n node+176<=limit /\ exists idx,Ya s(strlit "idx")idx /\ w2n idx<16.

Lemma Yjhp {F} ext(s t:state 64 F)q parent limit:
Ya s(Y6j ext)q ->Ya s YbF parent ->YbML s ext limit ->
evaluate(Yavc(Y6j ext),s)=(None,t) ->
holds(Yeno q limit)(memory t).
Proof.
intros Q T(node & Nn & Inputs)E;exists node.
destruct ext.
- destruct Inputs as(Room & seg & len & S & L).
destruct(Yer8 _ _ _ _ _ _ _ Q T Nn S L E)as(_ & _ & _ & Mem).
split;[|left;split;[|exact Room]];rewrite Mem,YSp;try reflexivity;repeat constructor.
- destruct Inputs as(Room & idx & Iw & Cap).
destruct(Yeex _ _ _ _ _ _ Q T Nn Iw E)as(_ & _ & _ & Mem).
split;[|right;split;[|split;[exact Room|exists idx;split;[|exact Cap]]]];
rewrite Mem,YSp;try reflexivity;repeat constructor.
Qed.
End QqX.

Module QHt.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD Qa7 QCF.
Import QqX QhP.
Definition YbtO m limit fs:=List.Forall
(fun q:word 64=>w2n q+40<=dimword 64 /\ holds(Yeno q limit)m)fs.

Lemma YdDe m m' limit fs low:
deletion_stack m low fs ->YbtO m limit fs ->
(forall a,low<=w2n a ->m' a=m a) ->YbtO m' limit fs.
Proof.
revert low;induction fs as[|q fs IH];intros low Chain Layout High;[constructor|].
destruct Chain as(Bound & Nz & Parent & Tail).
inversion Layout as[|? ? [Fit View]Views];subst;constructor.
- split;[exact Fit|].
eapply(Y1c _(fun a=>w2n a<low)m m');[| |exact View].
+ intros a Outside;apply High;lia.
+ intros a Read;change(a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w)in Read.
destruct Read as[Eq|[Eq|Eq]];subst a;rewrite Yq by lia;lia.
- apply(IH _ Tail Views);intros;apply High;lia.
Qed.

Lemma YhBi {F} ext(s t:state 64 F)sp fp fs limit:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
Ya s YbF(YDu fs) ->deletion_stack(memory s)(w2n sp)fs ->
YbtO(memory s)limit fs ->YbML s ext limit ->
evaluate(Ysk ext,s)=(None,t) ->
exists q,Ya t YbF q /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\ w2n q+40<=w2n sp /\ deletion_stack(memory t)(w2n q)(q::fs) /\
YbtO(memory t)limit(q::fs).
Proof.
intros C Sp Fp Range Top Stack Layout Inputs E.
assert(Fields:push_locals s ext).
{ destruct Inputs as(node & Nn & All);split;[now exists node|].
destruct ext;[exact(proj2 All)|destruct All as(_ & idx & Id & _);now exists idx]. }
destruct(YdhL ext s t sp fp fs C Sp Fp Range Top Stack Fields E)
as(q & T & G & Above & Room & Chain & High).
exists q;split;[exact T|split;[exact G|split;[exact Above|split;[exact Room|split;[exact Chain|]]]]].
constructor;[split;[pose proof(w2n_lt sp);lia|]|exact(YdDe _ _ _ _ _ Stack Layout High)].
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & Args & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,YyY in L;injection Args as <-.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Ge & Fit & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as <-.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(ptr:=Ypx(n2w 40)sp)in *.
assert(Q:Ya entry(Y6j ext)ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Y6j ext<>key ->Ya s key w ->Ya entry key w)
by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(Par:Ya entry YbF(YDu fs))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Fresh:YbML entry ext limit).
{ destruct Inputs as(node & Nn & All);exists node;split;[apply Other;[destruct ext;discriminate|exact Nn]|].
destruct ext;[destruct All as(B & seg & len & S & Ls);split;[exact B|exists seg,len;split]|destruct All as(B & idx & Id & Cap);split;[exact B|exists idx;split;[|exact Cap]]];
(apply Other;[discriminate|assumption]). }
pose proof(Yjhp ext entry u ptr _ limit Q Par Fresh Fill)as View.
assert(New:Ya u YbF ptr).
{ destruct(YeA2 ext entry u ptr _ Q Par)as(ws & (_ & New & _) & _).
- destruct Fresh as(node & Nn & All);split;[now exists node|];destruct ext;[exact(proj2 All)|destruct All as(_ & idx & Id & _);now exists idx].
- exact Fill.
- exact New. }
assert(T':Ya(YcP s u(Y6j ext))YbF ptr)by(apply YcI;[destruct ext;discriminate|exact New]).
unfold Ya in T,T';rewrite T' in T;injection T as <-;exact View.
Qed.
End QHt.

Module QH7.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD.
Import QbD.
Lemma Ye4z {F} (s t:state 64 F)f args params body:
FLOOKUP(code s)(strlit f)=Some(params,(body,One)) ->
evaluate(Yczi f args,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros D E;unfold Yczi in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
unfold lookup_code in E;rewrite D in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(bool_decide(shape_of v=One))eqn:S;[|discriminate].
apply bool_decide_spec in S;destruct(Ye4 v S)as(w & ->).
destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate].
exists w;unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YlGu {F}(s t:state 64 F):
code s=Yi ->evaluate(Ycdk,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros C E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YavN)as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
destruct(negb _).
- eapply Ye4z;[|exact E];rewrite C;vm_compute;reflexivity.
- destruct(Ya3 _ _ _ _ E)as(mid & Store & Call).
eapply Ye4z;[|exact Call];rewrite(evaluate_code_invariant _ _ _ _ Store),C;vm_compute;reflexivity.
Qed.
End QH7.

Module QcpZ.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD.
Import QHt QH7.
Theorem YeDM {F}(s t:state 64 F)q fs hp fp sp low limit res:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
w2n fp<=low ->limit<=w2n fp ->Ya s YbF q ->Ya s(strlit "res")res ->
deletion_stack(memory s)low(q::fs) ->YbtO(memory s)limit(q::fs) ->
evaluate(Ypq,s)=(None,t) ->
exists next rv,YaL t next fp sp /\YbK next fp sp /\
Ya t YbF(YDu fs) /\Ya t(strlit "res")rv /\
deletion_stack(memory t)(w2n q+40)fs /\YbtO(memory t)limit fs.
Proof.
intros M P O Low Ceiling T R Chain Layout Run.
inversion Layout as[|? ? [Fit(node & Cell & Contents)]Remaining];subst.
rewrite YcEL in Run;destruct(YdH _ _ _ _ _ _ Run)as(v & u & Read & Body & ->).
pose proof(YPb s q 8 node v T Cell Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in *.
assert(Env:Ya entry YbF q /\Ya entry(strlit "fnode")node /\Ya entry(strlit "res")res).
{ unfold entry,Ya,YbF in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Env as(Te & Nd & Re).
assert(Slots:YfgQ entry fp).
{ eapply(YkAa entry q node res fp limit Te Nd Re Cell);[now exists node|exact Ceiling]. }
destruct(Ya3 _ _ _ _ Body)as(mid & Finish & Pop).
destruct(YjB7 entry mid hp fp sp M P O Slots Finish)as(next & Rise & Ptr & Ord & High).
assert(Tm:Ya mid YbF q).
{ unfold Ya;rewrite(Ybl YbF Ycdk eq_refl _ _ _ Finish I);exact Te. }
assert(Links:deletion_stack(memory mid)low(q::fs)).
{ apply(YcCe(memory s)_ _ _ Chain);intros a H;apply High;lia. }
destruct(Ykbj mid u low q fs Tm Links Pop)as(Next & Tail).
destruct(YlGu entry mid(proj1 M)Finish)as(rv & Result).
destruct(YcU _ _ _ _ Pop)as(x & ReadPop & ->).
exists next,rv;split;[exact Ptr|split;[exact Ord|split;[apply YcI;[discriminate|exact Next]|]]].
split.
- apply YcI;[discriminate|];unfold Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Result.
- split;[exact Tail|].
destruct Chain as(Bound & Nz & Parent & Rest).
apply(YdDe(memory s) (memory mid)limit fs(w2n q+40)Rest Remaining).
intros a H;apply High;lia.
Qed.
End QcpZ.

Module QHz.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD.
Import QcpZ QHt QaUk.
Import QaH Qdx Qay.
Definition YbNg {F}(s:state 64 F)fs limit:=
exists hp fp sp low res,YaL s hp fp sp /\YbK hp fp sp /\
w2n fp<=low /\limit<=w2n fp /\Ya s YbF(YDu fs) /\Ya s(strlit "res")res /\
deletion_stack(memory s)low fs /\YbtO(memory s)limit fs.

Theorem Ykx3 {F}(s t:state 64 F)fs limit r k:
mapped s ->YbNg s fs limit ->evaluate(While YjV Ypq,s)=(r,t) ->
r<>Some TimeOut ->source_work YI(While YjV Ypq)s=Some k ->
k<=4+(4+YlO Ypq Ycdn)*Ycdm.
Proof.
intros M Start E NT W.
assert(Cap:possible_pops fs<=Ycdm).
{ destruct Start as(hp & fp & sp & low & rv & P & O & Low & Ceiling & T & R & Stack & Layout).
pose proof(Yeu9 _ _ _ Stack)as Count.
change(possible_pops fs<=1+(heapEnd+39-Ybmk)/40).
destruct O as(_ & _ & B & _).
assert(Ybmk<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(heapEnd+39-low)/40<=(heapEnd+39-Ybmk)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>mapped st /\exists frames,YbNg st frames limit /\n=possible_pops frames).
set(price:=YlO Ypq Ycdn).
assert(B:k<=YI(While YjV Ypq)+(YI(While YjV Ypq)+price)*possible_pops fs).
{ eapply(YnI YI YjV Ypq inv price);
[|exact(conj M(ex_intro _ fs(conj Start eq_refl)))|exact E|exact NT|exact W].
intros st n v out u(Ms & frames & Ready & ->)G Nz Clock Run Good.
destruct Ready as(hp & fp & sp & low & rv & P & O & Low & Ceiling & Top & Result & Stack & Layout).
destruct frames as[|q tail].
- unfold YjV,Yyv in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as <-;contradiction.
- split;[intros h H;exact(YlGt(dec_clock st)out u h Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_ <? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(Yb9P Ypq eq_refl F _ _ Run)].
pose proof(YeLV(dec_clock st)u Ms Run)as Dom.
change(Ya st YbF q)in Top;change(YMk st "top"<heapEnd)in Dom;
unfold YMk in Dom;fold YbF in Dom;rewrite(YvB w2n _ _ _ Top)in Dom.
destruct(YeDM(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)
as(next & val & Ptr & Ord & Next & Res & Rest & Layout').
exists(possible_pops tail);split;[cbn[possible_pops];apply N.ltb_lt in Dom;rewrite Dom;lia|].
split;[exact(YP _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q & _);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YI(While YjV Ypq))with 4 in B;unfold price in B;nia.
Qed.
End QHz.

Module QEQ.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import Qa5 QHz QbmL QqN QbvT.
Definition Yck9 {F} root(start:state 64 F):=forall s mid,
reached root start(Yh guestFn__mpt_delete_node_body)s ->mapped s ->
evaluate(While Yff YiH,delete_start s)=(None,mid) ->
Yal YjV mid=true ->exists fs,YbNg mid fs scratchStart.
Theorem Ygg1 {F}root(start:state 64 F):
Yck9 root start ->
Ycj root start(Yh guestFn__mpt_delete_node_body)Ydde.
Proof.
intros Descent s r t k At M.
assert(B:YbV s(Yh guestFn__mpt_delete_node_body) (2+(2+(2+(1+(YdoT+(1+(Yd2F+2)))))))).
{ do 3(apply Ybcv;intros ? [= <-]_).
change(YbV(delete_start s) (Seq(While Yff YiH)
(Seq(While YjV Ypq)(panLang.Return(named "res")))) (1+(YdoT+(1+(Yd2F+2))))).
apply Yze.
- intros o u h;exact(YjBH(delete_start s)o u h M).
- intros mid Down.
apply Yze.
+ intros o u h;destruct(Yal YjV mid)eqn:Guard.
* destruct(Descent s mid At M Down Guard)as(fs & Ready).
exact(Ykx3 mid u fs scratchStart o h(YP _ _ _ _ Down M)Ready).
* intros Run NT Work;rewrite Ybn in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as <-.
unfold Yd2F;apply N.le_add_r.
+ intros u _ o z h _ _ W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-;reflexivity. }
exact(B r t k).
Qed.
Theorem YkXi {F}(s:state 64 F):mapped s ->
Yck9 QG.entry_call s ->
Ycj QG.entry_call s(Yh guestFn_mpt_set)YaKB.
Proof.
intros M Slots;pose proof(proj1 M)as C;set(root:=QG.entry_call).
pose proof(Y8I root s _ _ _ _ _ _(YcEf root s)YckB(Yjhu s C))as Ins.
pose proof(Y8I root s _ _ _ _ _ _ Ins YcNu(Ygg1 root s Slots))as Both.
pose proof(YoB YNJ(fun m=>Ykr root s(YaZ m)) (Ya1P root s)YbAr _ Both)as Env.
exact(Env _ _ _ _ _ YaGw YkXh).
Qed.
End QEQ.

Module QbyE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.


Lemma YgcO {F} (s t:state 64 F)killed p size off:
code s=Yi ->Ya s(strlit "node")killed ->evaluate(YV4,s)=(None,t) ->
w2n killed+32<dimword 64 ->w2n p+size<dimword 64 ->off+8<=size ->
(killed=p \/Yajr killed 32 p size) -> (off=0 \/32<=off) ->
memory t(p+n2w off)%w=memory s(p+n2w off)%w.
Proof.
intros C Node Run K P O Sep Fld;rewrite(proj2(YaHV s t killed C Node Run)).
destruct(decide _)as[Inside|];[|reflexivity]. exfalso;unfold Yajr in Sep.
destruct Inside as[Eq|[Eq|[Eq|[]]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;destruct Sep as[->|Apart];lia.
Qed.


Import QauW Qpt.
End QbyE.

Module Qbjm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Definition Yfxf {F} (s:state 64 F) (live:word64->Prop) (node hp st pad:word64):=
let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in let ptr:=byte_align value in
sourceBase<=w2n node /\aligned 3 node /\w2n node+176<=w2n hp /\w2n hp<=w2n Yy /\
aligned 3 st /\aligned 3 pad /\after_workspace st pad node /\memory s node=panSem.Word(n2w 3) /\
w2n vlen<=heapEnd /\
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\Yajr ptr 8 node 176) /\
(forall i,i<16 ->YmR(memory s)node i<>n2w 0 ->live(YmR(memory s)node i)) /\
(forall c,live c ->w2n c+32<=w2n hp /\after_workspace st pad c /\Yajr c 32 node 176 /\
ordinaryDomain(c+n2w 16)%w /\w2n(theWord(memory s(c+n2w 16)%w))<=heapEnd /\
((n2w 0<+vlen)%w=true ->Yajr ptr 8 c 32)) /\
(forall c d,live c ->live d ->c=d \/Yajr c 32 d 32).
Theorem Yfxg {F} (s:state 64 F)live node hp st pad:mapped s ->
Yfxf s live node hp st pad ->YazY s node hp st pad.
Proof.
intros M(Base & Al & Size & Lim & As & Ap & WS & Tag & VL & Value & Members & Obj & Apart).
apply(YkbN s node hp st pad M Base Al Size Lim As Ap WS Tag VL Value).
- intros i I Non;destruct(Obj _(Members i I Non))as(CS & CW & CA & _);auto.
- intros i I Need;pose proof(Members i I(proj1 Need))as Live.
destruct(Obj _ Live)as(_ & _ & _ & Dom & SizeC & ValueC).
split;[exact Dom|split;[exact SizeC|split;[intros j J N;apply Apart;[exact Live|apply Members;assumption]|exact ValueC]]].
Qed.
End Qbjm.

Module Qb1N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Definition Yawv:list(word64*field_source):=
[(n2w 0,field_literal(n2w 1));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "vptr"));(n2w 56,field_local(strlit "vlen"))].
Lemma YdDp {F} (s t:state 64 F)base nib nlen ptr len ret:
Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yan4 guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 1) /\ memory t(base+n2w 48)%w=panSem.Word ptr /\memory t(base+n2w 56)%w=panSem.Word len.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)Yawv ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YbEx(strlit "nd")Yawv s t base ret Base V Run)as W.
unfold Ya in *.
split;[rewrite <-(proj1 WORD_ADD_0 base)at 1|split];
match goal with |-memory t ?a=_=>specialize(W a);cbn[Yawv Yau0 field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Theorem YiSf {F} (s t:state 64 F)hp nib nlen ptr len ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
w2n len<=heapEnd ->
((n2w 0<+len)%w=true ->memaddrs s(byte_align ptr) /\ w2n(byte_align ptr)+8<=w2n hp) ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\Yb2s t(Yaa hp(n2w 64))hp.
Proof.
intros Map H Lim Nib Nlen Ptr Len Size Data Run.
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Yado s t hp ret(proj1 Map)H Lim Sc Run)as(Ret & End & _);split;[exact Ret|].
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "vptr")ptr /\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & P & L);destruct(YdDp entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind & Field & Length).
assert(V:forall off f,In(off,f)Yawv ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YhdJ(strlit "nd")Yawv entry u hp ret Nd V Tail)as Valid.
assert(A48:memaddrs entry(hp+n2w 48)%w)by(apply(Valid _(field_local(strlit "vptr")));cbn;tauto).
assert(A56:memaddrs entry(hp+n2w 56)%w)by(apply(Valid _(field_local(strlit "vlen")));cbn;tauto).
pose proof(evaluate_invariants _ _ _ _ Tail)as(EntryDomain & _).
destruct(YcQB u ptr len)as(vf & First).
{ intros Pos;change(memaddrs u=memaddrs s)in Domain;rewrite Domain;exact(proj1(Data Pos)). }
exists ptr,len,vf;cbn[YcP set_locals];change(memaddrs u=memaddrs s)in Domain;repeat split;try assumption;try(rewrite Domain;assumption).
- change(memaddrs u(hp+n2w 48)%w);now rewrite EntryDomain.
- change(memaddrs u(hp+n2w 56)%w);now rewrite EntryDomain.
- intro Pos;pose proof(proj2(Data Pos));lia.
Qed.
End Qb1N.

Module QbyF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qb1N.
Lemma leaf_tail_cache {F} (s t:state 64 F)base nib nlen ptr len ret:
Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yan4 guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)Yawv ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YbEx(strlit "nd")Yawv s t base ret Base V Run)as W.
unfold Ya in *.

match goal with |-memory t ?a=_=>specialize(W a);cbn[Yawv Yau0 field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YhA8 {F} (s t:state 64 F)hp nib nlen ptr len ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memaddrs t(hp+n2w 16)%w.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "vptr")ptr /\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & P & L);pose proof(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as Cache.
assert(V:forall off f,In(off,f)Yawv ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YhdJ(strlit "nd")Yawv entry u hp ret Nd V Tail)as Valid.
assert(D16:memaddrs entry(hp+n2w 16)%w)by(apply(Valid _(field_literal(n2w 0)));cbn;tauto).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as D;split;[exact Cache|change(memaddrs u(hp+n2w 16)%w);now rewrite D].
Qed.
End QbyF.

Module Qadu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.



Definition Ye9E br key:exp 64:=Op Add[Var Local br;panLang.Const(n2w 32);Panop Mul[LoadByte(Var Local key);panLang.Const(n2w 8)]].
Lemma Ydai {F} (s:state 64 F)br key node(src:word64)i:
Ya s br node ->Ya s key src ->eval s(LoadByte(panLang.Const src))=Some(ValWord(n2w i)) ->
eval s(Ye9E br key)=Some(ValWord(slot_address node i)).
Proof.
intros B K Byte;assert(R:eval s(LoadByte(Var Local key))=Some(ValWord(n2w i)))by(cbn[eval]in Byte|-*;rewrite K;exact Byte).
unfold Ye9E;cbn[eval extra.OPT_MMAP]in R|-*;rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma Ycqx {F} (s t:state 64 F) (k:word64):
memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align k)=memory s(byte_align k) ->
eval t(LoadByte(panLang.Const k))=eval s(LoadByte(panLang.Const k)).
Proof. intros D BE W;cbn[eval ValWord];unfold mem_load_byte;rewrite D,BE,W;reflexivity. Qed.
End Qadu.

Module Qag9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Definition YbQB k l v vl:list(exp 64):=[Op Add[Var Local k;panLang.Const(n2w 1)];Op Sub[Var Local l;panLang.Const(n2w 1)];Var Local v;Var Local vl].
Definition Ya9S lf k l v vl:=DecCall lf One(strlit "node_new_leaf")(YbQB k l v vl)
(panLang.Store(Ye9E(strlit "br")k)(Var Local lf)).
End Qag9.

Module Qaha.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.
Definition YblW key ptr len:prog 64:=Seq(panLang.Store(increment key(n2w 160))(Var Local ptr))(panLang.Store(increment key(n2w 168))(Var Local len)).
End Qaha.

Module QagU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.


Definition Y6J lf k l v vl:=If(Cmp Equal(Var Local l)(panLang.Const(n2w 0)))
(YblW(strlit "br")v vl)(Ya9S lf k l v vl).




Definition fresh_split_pool {F} (s:state 64 F)node hp:=exists live,
Yfxf s live node hp Yc3 Yc2 /\forall c,live c ->w2n node+176<=w2n c.
End QagU.

Module QaxM.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import QbN QA2 Qcf1 QTn Qbc QdB QZ QaY.
Import Qxy Qd3 Qa0 Qav Qfx Qdr.
Lemma YglW {F} full d p size dst:
nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->2*size<=dimword 64 ->
forall x(s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->
Yx4 s dst(2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size<y+d /\cursor t(strlit "i")(strlit "n")y size /\Ya t(strlit "out")dst /\Yx4 t dst(2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YXf _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done];[|injection E as <-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(YY6 p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as(I & Narg).
assert(P:Yx4 u dst(2*(x+d)))by(apply(YjMB d 0 p Shape(dec_clock s)u dst x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(YhS _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhS _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhS _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
exact(IH(size-(x+d))ltac:(lia)(x+d)eq_refl u t Go(conj I' N')D' P E).
Qed.
Theorem YgfB {F} (s t:state 64 F)dst n ret:
Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->2*w2n n<=dimword 64 ->
evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->Yx4 t dst(2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & final & [= <-] & Run & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _ Yan0 a b w eq_refl)Run)as(u & Wide & Tail).
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _ Ybhv a b w eq_refl)Tail)as(z & Narrow & Ret).
assert(DS:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(YglW true 4 Yan0(w2n n)dst(proj1 Ydx7)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS ltac:(intros j J;lia)Wide)as(x & Bound & C & Du & Data).
destruct(YglW false 1 Ybhv(w2n n)dst(proj2 Ydx7)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z(proj1 Bound)C Du Data Narrow)as(y & Stop & _ & _ & Full).
assert(Eq:y=w2n n)by lia;subst y;pose proof(YoG _ _ _ Ret)as ->;exact Full.
Qed.
Theorem YgfA {F} (s t:state 64 F)dst n ret:
Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->
evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->Yx4 t dst(2*w2n n).
Proof. intros D N Fit Bound Run;exact(YgfB s t dst n ret D N Fit ltac:(lia)Run). Qed.
End QaxM.

Module QbmO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import Qdr QaES QaDg Qbta.
Lemma Yfw3 {F} (s z:state 64 F)base pc ls sh value :
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+176<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YalQ z base 22.
Proof.
intros C L A room clear;unfold lookup_code in L;rewrite C,YX1 in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
intros j J;refine(YbBu 176 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A room clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ycs1 {F} (s t:state 64 F)base value :
code s=Yi -> FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yy -> aligned 3 base ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->
memory t base=panSem.Word(n2w 3) /\forall j,0<j<22 ->memory t(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C H safe aligned_base E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn[extra.OPT_MMAP eval]in args;injection args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ init)as Cu.
apply(YdK _ _(n2w 176)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p & start & reserve & ceiling & -> & mem & glob);change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p))in start;rewrite H in start;injection start as <-.
pose proof(reserve safe)as size_bound;change(w2n(n2w 176:word 64))with 176 in size_bound.
assert(room:w2n base+176<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(nd:=set_var _ _ _)in fields;destruct(Yp5 _ _ _ _ _ _ fields)as(vs & pc & ls & sh & ret & z & args & L & clear & tail).
cbn[extra.OPT_MMAP eval]in args;unfold nd in args;cbn[set_var set_locals locals]in args;rewrite FLOOKUP_UPDATE in args;injection args as <-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(Yfw3 nd z base pc ls sh ret Cn L aligned_base room clear)as Zero.
set(after:=set_locals(locals nd)z)in tail.
assert(W:Ya after(strlit "nd")base)by(unfold Ya,after,nd;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(fs:=[(n2w 0:word64,field_literal(n2w 3))]).
assert(V:forall off f,In(off,f)fs ->exists v,field_value after f=Some(Val v))by(intros off f[Pair|[]];injection Pair as E1 E2;subst off f;eexists;reflexivity).
pose proof(YbEx(strlit "nd")fs after v base value W V tail)as Read.
cbn[fs Yau0 field_value]in Read;rewrite(proj1 WORD_ADD_0)in Read.
split.
- specialize(Read base);destruct(decide(base=base));[now injection Read|contradiction].
- intros j J;specialize(Read(base+n2w(8*j))%w);destruct(decide _)as[Eq|Ne].
+ apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
+ change(memory after(base+n2w(8*j))%w)with(memory z(base+n2w(8*j))%w)in Read;rewrite(Zero j ltac:(lia))in Read;now injection Read.
Qed.
End QbmO.

Module Qaed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import QbmO QAb Qadu QaB QagU Qag9 Qan Qdr.
Import Qab Qaa ProtectedGlobal Qa2 QG Qpq QbY.
Definition split_body:=Yh guestFn__create_branch_from_two_leaves.
End Qaed.

Module QzW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.
Import QagU Qxy QaxM QTn Qaed.
Definition Yxs {F} (s:state 64 F) (key len:word64)(floor:N):=
w2n key+w2n len<=floor /\Yx4 s key(w2n len).


Lemma Ygrx {F} (s:state 64 F)key len floor off:
floor<dimword 64 ->Yxs s key len floor ->off<=w2n len ->
Yxs s(key+n2w off)%w(n2w(w2n len-off))floor.
Proof.
intros Bound(Fit & Bytes)Off;unfold Yxs;rewrite w2n_n2w,N.mod_small by lia;rewrite Yq by lia.
split;[lia|intros i I;replace((key+n2w off)+n2w i)%w with(key+n2w(off+i))%w;[apply Bytes;lia|rewrite <-word_add_n2w;word_ring]].
Qed.
Theorem Yh8N {F} (s t:state 64 F)dst n floor ret:
Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->
Yxs t dst(n2w(2*w2n n))floor.
Proof.
intros D N Fit Cap Lim Run;unfold Yxs;rewrite w2n_n2w,N.mod_small by lia.
split;[exact Cap|exact(YgfA s t dst n ret D N Fit ltac:(lia)Run)].
Qed.
End QzW.

Module Qcp0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.
Import QagU Qxy QaxM QTn Qaed.
Import QzW Qbc Qae.
Definition YcYQ src len dest:prog 64:=panLang.Call(Some(None,None))(strlit "key_to_nibbles")[src;len;dest].
Lemma Yh8O {F} (s t:state 64 F)src size dest n dst floor:
code s=Yi ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->
w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(YcYQ src size dest,s)=(None,t) ->
Yxs t dst(n2w(2*w2n n))floor /\globals t=globals s /\locals t=locals s.
Proof.
intros C N D Fit Room Limit Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & ret & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as <-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst /\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out & Count);split;[exact(Yh8N entry z dst n floor ret Out Count Fit Room Limit Body)|].
exact(conj(proj1(YbuY entry z dst n ret Out Count Fit ltac:(lia)Body))eq_refl).
Qed.
End Qcp0.

Module QEf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.
Import QagU Qxy QaxM QTn Qaed.
Import QzW Qbc Qae.
Import QaB Qcp0 Qb1z.
Definition YcVs hashed:exp 64:=if hashed:bool then panLang.Const(n2w 32)else Var Local(strlit "klen").
Definition YdCv hashed:exp 64:=if hashed:bool then panLang.Const(n2w 64)else Panop Mul[panLang.Const(n2w 2);Var Local(strlit "klen")].
Definition YcPj hashed key src:prog 64:=DecCall key One(strlit "alloc")[YdCv hashed]
(Seq(YcYQ src(YcVs hashed)(Var Local key))
(panLang.Return(panLang.RStruct[Var Local key;YdCv hashed]))).
Definition key_words hashed(n:word64):=if hashed:bool then 32 else w2n n.
Lemma YcVy {F} (s:state 64 F)hashed n:Ya s(strlit "klen")n ->
eval s(YcVs hashed)=Some(ValWord(n2w(key_words hashed n))) /\eval s(YdCv hashed)=Some(ValWord(n2w(2*key_words hashed n))).
Proof.
intros L;destruct hashed;[split;reflexivity|]. cbn[key_words YcVs YdCv eval extra.OPT_MMAP];rewrite n2w_w2n,L.
split;[reflexivity|cbn[ValWord andb list.EVERY forallb List.map pan_op option_map option.OPTION_BIND];rewrite L;change(Some(ValWord(n2w 2*n)%w)=Some(ValWord(n2w(2*w2n n))));rewrite <-word_mul_n2w,n2w_w2n;reflexivity].
Qed.
Definition YeqE {F} (s:state 64 F)hp(bytes:N) (ret:panSem.v 64):=
let n:=n2w bytes:word64 in let next:=Yaa hp n in
ret=panSem.RStruct[ValWord hp;ValWord n] /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord next) /\
w2n next<=w2n Yy /\Yxs s hp n(w2n next).
Theorem YfTp {F} (s t:state 64 F)hp n hashed key src ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->
evaluate(YcPj hashed key src,s)=(Some(panSem.Return ret),t) ->YeqE t hp(2*key_words hashed n)ret.
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in *;set(bytes:=2*count)in *.
destruct(YcVy s hashed n L)as(_ & Size);destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & z & u & Args & Look & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as <-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yet in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(YdK _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & Room & Cap & -> & _ & G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp /\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K & Le);destruct(YcVy entry hashed n Le)as(Count & _).
destruct(YaB(YcYQ src(YcVs hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y & Call & End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
destruct(Yh8O entry y src _(Var Local key)(n2w count)hp(w2n(Yaa hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as(Slice & Gl & Loc).
assert(YK:Ya y key hp)by(unfold Ya;rewrite Loc;exact K).
assert(YL:Ya y(strlit "klen")n)by(unfold Ya;rewrite Loc;exact Le).
destruct(YcVy y hashed n YL)as(_ & Bytes).
rewrite evaluate_eqn in End;cbn[evaluate_body eval extra.OPT_MMAP]in End;rewrite YK,Bytes in End.
cbn[option.OPTION_BIND]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
unfold YeqE;fold count bytes;split;[reflexivity|split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w bytes))));rewrite Gl;change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|split;[exact Cap|rewrite W in Slice;exact Slice]]].
Qed.
End QEf.

Module QEX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.
Import QagU Qxy QaxM QTn Qaed.
Import QzW Qbc Qae.
Import QaB Qcp0 Qb1z.
Import QEf ProtectedGlobal Qa2 QAJ.
Definition YdVO:=match Yh guestFn_mpt_nibble_key with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition Ybgt:prog 64:=panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "key");Var Local(strlit "klen");Var Global(strlit "mpt_hash_scratch")].
Definition YeqC:=YcPj true(strlit "nb")(Var Global(strlit "mpt_hash_scratch")).
Definition YiA0:=YcPj false(strlit "nb2")(Var Local(strlit "key")).
Example key_conversion_cases:Yh guestFn_mpt_nibble_key=Seq(If YdVO(Seq Ybgt YeqC)panLang.Skip)YiA0.
Proof. reflexivity. Qed.
Lemma YfTq {F} (s t:state 64 F)mode k src:evaluate(YcPj mode k src,s)<>(None,t).
Proof.
intro Run;destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & z & u & _ & _ & _ & Tail & _).
destruct(Ya3 _ _ _ _ Tail)as(y & Call & R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval y _)as[w|];[destruct(_<=?_)|];discriminate.
Qed.
Example key_hash_preserves_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)Ybgt=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcEh {F} (s t:state 64 F)hp n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->
evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists hashed,w2n hp+2*key_words hashed n<=w2n(Yaa hp(n2w(2*key_words hashed n))) /\
YeqE t hp(2*key_words hashed n)ret /\exists cond,eval s YdVO=Some(ValWord cond) /\hashed=negb(bool_decide(cond=n2w 0)).
Proof.
intros Code Hp Lim N Fit Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YdVO)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq Ybgt YeqC,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya3 _ _ _ _ Secure)as(z & Hash & Rest);exfalso;exact(YfTq z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaB Ybgt _ s t ret eq_refl Secure)as(z & Hash & Enc).
pose proof(YbD _ _(Ybw _ 16)Ybgt key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybl _ Ybgt eq_refl s z None Hash Logic.I);exact N).
pose proof(YfTp z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Data.
exists true;split;[destruct Data as(_ & _ & _ & A & _);exact A|split;[exact Data|exists cond;auto]].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YfTp s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Data.
exists false;split;[destruct Data as(_ & _ & _ & A & _);cbn[key_words]in A;rewrite w2n_n2w,(N.mod_small(2*w2n n))in A by lia;exact A|split;[exact Data|exists cond;auto]].
Qed.
End QEX.

Module QqI.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD Qa7 QCF.
Import Qib QqX Qxy QTn.
Definition YcNS:exp 64:=LoadByte(Op Add[Var Local(strlit "key");Var Local(strlit "level")]).
Definition YaNv:=Dec(strlit "idx")One YcNS(Ysk false).
Fixpoint index_declarations(p:prog 64):list(prog 64):=
match p with
|Dec k _ _ b=>if bool_decide(k=strlit "idx")then p::index_declarations b else index_declarations b
|Seq a b|If _ a b=>index_declarations a++index_declarations b
|While _ b|DecCall _ _ _ _ b=>index_declarations b
|_=>[]end.


Lemma Yfw7 {F}(s:state 64 F)key level count node limit v:
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "node")node ->
Yx4 s key count ->w2n level<count ->w2n node+176<=limit ->
eval s YcNS=Some v ->YbML(set_var(strlit "idx")v s)false limit.
Proof.
intros K L Nn Bytes Index Room Read.
destruct(Ybzd s _(Bytes _ Index))as(i & Small & Scalar).
rewrite(n2w_w2n level)in Scalar.
unfold YcNS in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,L in Read.
change(eval s(LoadByte(panLang.Const(key+(level+n2w 0))%w))=Some v)in Read.
rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as <-.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn|].
split;[exact Room|exists(n2w i);split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite w2n_n2w,N.mod_small;[exact Small|change(i<18446744073709551616);lia].
Qed.
End QqI.

Module QF1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import asm.
Import Q89 Qe5 Qib.
Definition YbFt:=Cmp Lower(Var Local(strlit "pl"))(Var Local(strlit "sl")):exp 64.
Definition Yesr:=If YbFt(Assign Local(strlit "res")(Var Local(strlit "node")))(Ysk true).
Definition Ybqo:=DecCall(strlit "pl")One(strlit "common_prefix_length")YaBV Yesr.
Definition YduI(p:prog 64):=match p with DecCall k _ f[panLang.Const w] (Seq(panLang.Store _(Var Local src))_)=>
bool_decide(k=strlit "fr") &&bool_decide(f=strlit "scratch_alloc") &&bool_decide(w=n2w 40) &&bool_decide(src=strlit "top")|_=>false end.
Example delete_extension_route:unique_route[binding_tail;conditional_no]YduI Ybqo(Ysk true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ykso {F}(start s:state 64 F)key level len seg sl:
code start=Yi ->reached QG.entry_call start(Ysk true)s ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->w2n level<=w2n len ->
w2n level+w2n sl<=w2n len.
Proof.
intros C At K Le L Seg Sl Cap.
destruct(Ye9 _ _ _ _ _ _ delete_extension_route C At)as(st & Site & Path).
pose proof(YN _ _ C _ _ Site)as Cs.
destruct Path as(q & u & [= <-] & B & q2 & fin & [= <-] & Cond & _ & <-).
destruct(YoS _ _ _ _ _ _ _ _ _ _ delete_extension_route Cs B)
as(pc & ls & rt & val & z & Enter & Exec & ->).
inversion Cond;subst.
match goal with G:eval _ YbFt=Some(ValWord ?b),H:(if negb _ then _ else _)=_ |- _=>
destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
unfold Ya in K,Le,L,Seg,Sl;cbn[set_var set_locals locals]in K,Le,L,Seg,Sl;rewrite FLOOKUP_UPDATE in K,Le,L,Seg,Sl.
destruct(YbIx st z pc ls rt val seg sl key level len Cs Seg Sl K Le L Enter Exec)
as(pl & -> & Wsl & Wlen).
rewrite word_sub_w2n in Wlen by(apply WORD_LS;lia).
change(Ya st(strlit "sl")sl)in Sl.
match goal with G:eval _ YbFt=_ |- _=>rename G into Guard end.
unfold YbFt in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite !FLOOKUP_UPDATE in Guard.
change((match FLOOKUP(locals st)(strlit "sl")with Some(panSem.Val(panSem.Word y))=>Some(ValWord(if(pl<+y)%w then n2w 1 else n2w 0))|_=>None end)=Some(ValWord w))in Guard.
rewrite Sl in Guard;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord w))in Guard;rewrite word_lo_w2n in Guard;destruct(N.ltb_spec(w2n pl)(w2n sl));[injection Guard as <-;discriminate Side|lia].
Qed.
End QF1.

Module QqK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqI Qe5 QqX QaU Qch Qol Qxy.
Definition YezF(p:prog 64):=match p with Dec k _(LoadByte _) (DecCall fr _ f _ _)=>
bool_decide(k=strlit "idx") &&bool_decide(fr=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Definition Ylxg:=Eval vm_compute in hd panLang.Skip(YeS(Yi6 YezF)QG.entry_call).
Example delete_terminal_route:unique_route[conditional_no]YezF Ylxg YaNv.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgLx {F}(start s:state 64 F)level len:
code start=Yi ->reached QG.entry_call start YaNv s ->
Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
w2n level<=w2n len ->w2n level<w2n len.
Proof.
intros C At Lv Kl Cap;destruct(Ye9 _ _ _ _ _ _ delete_terminal_route C At)as(st & Site & q & u & [= <-] & Edge & _ & <-).
inversion Edge;subst.
match goal with H:(if negb(bool_decide(?b=n2w 0))then _ else _)=_ |- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
pose proof(YbcM _ _ _ _ _ Lv Kl)as G.
match goal with H:eval _(Cmp _ _ _)=Some(ValWord _) |- _=>rewrite G in H;destruct(bool_decide(level=len))eqn:Same;[injection H as <-;discriminate Side|]end.
assert(level<>len)by(intro Eq;subst;rewrite bool_decide_eq_true_2 in Same by reflexivity;discriminate).
assert(w2n level<>w2n len)by(intro Eq;apply H;rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity).
lia.
Qed.
End QqK.

Module QAW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QaY Qe5 QCF QaC QaP QbN QaJ Qd3 QU QF1.
Definition YcPV {F}(p:prog 64):=forall(s t:state 64 F)level sl,
Ya s(strlit "level")level ->Ya s(strlit "sl")sl ->
evaluate(p,s)=(None,t) ->Ya t(strlit "level")(level+sl)%w.
Lemma YhIX {F} p q:framed(strlit "level")p=true ->framed(strlit "sl")p=true ->
@YcPV F q ->@YcPV F(Seq p q).
Proof.
intros Fl Fs Next s t level sl L S E;destruct(Ya3 _ _ _ _ E)as(mid & First & Tail).
apply(Next mid t level sl);[unfold Ya;rewrite(Ybl _ _ Fl _ _ _ First I);exact L|
unfold Ya;rewrite(Ybl _ _ Fs _ _ _ First I);exact S|exact Tail].
Qed.
Lemma YiGN {F}:@YcPV F(Yavc(Y6j true)).
Proof.
let p:=eval hnf in(Yavc(Y6j true))in change(@YcPV F p).
repeat first[apply YhIX;[reflexivity|reflexivity|]].
intros s t level sl L S E;destruct(Ya3 _ _ _ _ E)as(mid & Step & End).
destruct(YcU _ _ _ _ Step)as(v & Read & ->).
cbn[eval OPT_MMAP]in Read;rewrite L,S in Read.
change(Some(ValWord(level+(sl+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
unfold Ya;lazymatch type of End with evaluate(?p,_)=_=>rewrite(Ybl(strlit "level")p eq_refl _ _ _ End I)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yer9 {F}:@YcPV F(Ysk true).
Proof.
intros s t level sl L S E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & _ & _ & _ & Run & ->).
apply YcI;[discriminate|].
lazymatch type of Run with evaluate(_,?en)=_=>apply(YiGN en u level sl)end;
try exact Run;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem Yfxi {F}(s t:state 64 F)level:
Ya s(strlit "level")level ->evaluate(Ysk false,s)=(None,t) ->
Ya t(strlit "level")(level+n2w 1)%w.
Proof.
intros L E;pose proof(YhS(strlit "level")(Ysk false)1 eq_refl s level L)as Step.
now rewrite E in Step.
Qed.
End QAW.

Module QGo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Definition YaGs {F}(start:state 64 F)keys(p:prog 64):=
forall s t key len level,reached QG.entry_call start p s ->QqR.word_locals keys s ->
Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->
evaluate(p,s)=(None,t) ->exists j,Ya t(strlit "level")j /\w2n j<=w2n len.
Lemma YikS {F}(start:state 64 F)keys p:framed(strlit "level")p=true ->YaGs start keys p.
Proof. intros Ok s t key len level At Words K L Lv B E;exists level;split;[unfold Ya;rewrite(Ybl _ _ Ok _ _ _ E I);exact Lv|exact B]. Qed.
Lemma cursor_seq {F}(start:state 64 F)keys a b:
forallb(fun k=>framed k a)(strlit "key"::strlit "klen"::keys)=true ->
YaGs start keys a ->YaGs start keys b ->YaGs start keys(Seq a b).
Proof.
intros Fr A B s t key len level At W K L Lv Room E;cbn[forallb]in Fr;apply Bool.andb_true_iff in Fr as(Fk & Fr);apply Bool.andb_true_iff in Fr as(Fl & Fw).
destruct(Ya3 _ _ _ _ E)as(u & First & Last).
destruct(A s u key len level(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))W K L Lv Room First)as(j & J & Cap).
eapply(B u t key len j);[eapply reached_child;[exact At|apply seq_right_run;exact First]| | | |exact J|exact Cap|exact Last].
- intros k In;destruct(W k In)as(v & V);exists v;unfold Ya;rewrite(Ybl k a(proj1(List.forallb_forall _ _)Fw k In)_ _ _ First I);exact V.
- unfold Ya;rewrite(Ybl _ _ Fk _ _ _ First I);exact K.
- unfold Ya;rewrite(Ybl _ _ Fl _ _ _ First I);exact L.
Qed.
Lemma YikT {F}(start:state 64 F)keys g a b:
YaGs start keys a ->YaGs start keys b ->YaGs start keys(If g a b).
Proof.
intros A B s t key len level At W K L Lv Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as Ch;destruct(negb _);
[exact(A _ _ _ _ _ Ch W K L Lv Room E)|exact(B _ _ _ _ _ Ch W K L Lv Room E)].
Qed.
Definition Ydqm k:=k<>strlit "key" /\k<>strlit "klen" /\k<>strlit "level".
Lemma YikP {F}(start:state 64 F)keys k e p:Ydqm k ->
(forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->
YaGs start(k::keys)p ->YaGs start keys(Dec k One e p).
Proof.
intros(Dk & Dl & Dj)Scalar Next s t key len level At W K L Lv Cap E.
destruct(YxH _ _ _ _ _ _ _ _ At E)as(v & u & Read & Ch & Run & ->).
destruct(Scalar s v Read)as(w & ->).
destruct(Next _ _ key len level Ch(Ycd5 keys s k w W)
(Yav _ _ _ _ _ Dk K)(Yav _ _ _ _ _ Dl L)(Yav _ _ _ _ _ Dj Lv)Cap Run)as(j & J & Bound).
exists j;split;[exact(YcI s u k _ _ Dj J)|exact Bound].
Qed.
Lemma YikL {F}(start:state 64 F)keys k f args p:Ydqm k ->
YaGs start(k::keys)p ->YaGs start keys(DecCall k One f args p).
Proof.
intros(Dk & Dl & Dj)Next s t key len level At W K L Lv Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Test;[|discriminate E];apply Bool.andb_true_iff in Test as(Sh & Rt);apply bool_decide_spec in Sh,Rt.
destruct(evaluate(p,_))as[o u]eqn:Tail;injection E as -> <-.
assert(Enter:QJ.entry_call s f args pc ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run Sh Rt))as Ch.
destruct(Ye4 _ Sh)as(w & ->);set(saved:=set_locals(locals s)z)in *.
destruct(Next _ _ key len level Ch(Ycd5 keys saved k w W)
(Yav saved _ _ _ _ Dk K)(Yav saved _ _ _ _ Dl L)(Yav saved _ _ _ _ Dj Lv)Cap Tail)as(j & J & Bound).
exists j;split;[exact(YcI s u k _ _ Dj J)|exact Bound].
Qed.
End QGo.

Module Qpi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QKj Qgg QnX QaM QJ QN QU QT Qak QaF Qap Qa7 QaX QZ QaJ QaC Qlu.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yaht {F} (caller:state 64 F):=caller_path YZr Yaam caller.
Lemma YkL9 {F} fields(caller s:state 64 F)rec(child:word 64):
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->
(forall off key,List.In(off,key)fields ->off<104 /\exists w,Ya s key w) ->
Yaht caller(fill_resume fields)s ->
globals caller=globals s /\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Sep Keys P.
- pose proof(YdFO YZr Yaam caller s eq_refl P)as ->;auto.
- destruct(YacM YZr Yaam caller s(Store(Yfl(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u & Put & Tail).
destruct(Keys off key(or_introl eq_refl))as(Bound & w & W).
destruct(YbE s u _(Var Local key)_ w(Ydy _ _ _ _ Rec)W Put)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Put)as(L & G).
destruct(IH u ltac:(rewrite G;exact Rec)Sep ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Mem].
split;[exact(eq_trans Global G)|intros a Hi;rewrite Mem by exact Hi;apply Other].
intro Eq;subst a;rewrite Yq in Hi by(pose proof(w2n_lt child);lia);lia.
Qed.

Lemma YbQe {F} (caller s:state 64 F)q:
Yaht caller(Seq panLang.Skip q)s ->Yaht caller q s.
Proof.
intro P;destruct(YacM YZr Yaam caller s panLang.Skip q eq_refl P)as(u & E & Rest).
rewrite evaluate_eqn in E;injection E as <-;exact Rest.
Qed.
Lemma YgUZ {F} (caller s:state 64 F)k sh f args q:
Yaht caller(DecCall k sh f args q)s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh /\
Yaht caller q(set_var k v(set_locals(locals s)mid)).
Proof. intros P;inversion P;subst;try discriminate;eauto 10. Qed.

Lemma return_state {F} (s t:state 64 F)e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)in |- *;[destruct(_<=?_)|];congruence. Qed.
Lemma Yg5H {F} (caller s:state 64 F)rec(child:word 64):
code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n child ->YiE s(strlit "csnap"::Yfw) ->
Yaht caller Ymh s ->
globals caller=globals s /\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
intros C Rec Sep Keys P.
pose proof(YbQe caller s _(YbQe caller s _ P))as Snap.
destruct(YgUZ caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YHX)Snap)as(pc & ls & rt & v & mid & (vs & Args & Look & Clock) & Run & Sh & Path).
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as <- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with Yaht _ _ ?st=>set(u:=st)in * end.
refine(YkL9 YHX caller u rec child Rec Sep _ Path).
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |-exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qpi.

Module Qpk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition setter_body:=Yh guestFn_mpt_set.
Definition Y26:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0)].
Definition YBp:prog 64:=panLang.Call(Some(Some(Local,strlit "root"),None))(strlit "_mpt_delete_node")Y26.
Definition Ybcf f(p:prog 64):=match p with panLang.Call _ n _=>bool_decide(n=f)|_=>false end.
Definition YfNC:=[binding_tail;declaration_tail;seq_first;conditional_yes].
Example delete_arm_origin:unique_route YfNC(Ybcf(strlit "_mpt_delete_node"))setter_body YBp.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition Yejr {F}(s:state 64 F):=exists hp n,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy /\
Ya s(strlit "klen")n /\2*w2n n+4<dimword 64.
Definition YcBb {F}(s:state 64 F):=exists key len floor,
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) /\Yxs s key len floor /\floor<=w2n Yy.

Theorem Yipv {F}(start s:state 64 F):
code start=Yi ->(forall st,reached QG.entry_call start setter_body st ->Yejr st) ->
reached QG.entry_call start YBp s ->YcBb s.
Proof.
intros C Input At.
destruct(Ye9 _ _ _ _ _ _ delete_arm_origin C At)as(st & Site & Path).
destruct(Input st Site)as(hp & n & Hp & Lim & K & Fit).
pose proof(YN _ _ C _ _ Site)as Cs.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & Decl & p3 & st3 & [= <-] & SeqEdge & p4 & st4 & [= <-] & Cond & _ & <-).
destruct(YoS _ _ _ _ _ _ _ _ _ _ delete_arm_origin Cs Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[OPT_MMAP eval]in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m"))as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEh entry z hp n val Cs Hp Lim En Fit Exec)as(mode & _ & Eq & _).
destruct Eq as(-> & _ & Cap & Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all: try match goal with H: (if ?b then _ else _)=_ |- _=>destruct b in H;[|discriminate H]end.
all: eexists;eexists;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End Qpk.

Module QEl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qch QcR QaU Qax Qao.
Definition invokes_name f(p:prog 64):=match p with panLang.Call _ n _|DecCall _ _ n _ _=>bool_decide(n=f)|_=>false end.
Definition Ybcc marker f site:=
YAm marker Yl2(fun n=>bool_decide(n=f)) /\
excludes_site(YhI marker Yl2)(fun _=>true)QG.entry_call=true /\
marker QG.entry_call=false /\YeS(invokes_name f)QG.entry_call=[site].
Lemma Ybmg {F} marker f site body(start en:state 64 F):
Ybcc marker f site ->marker body=true ->code start=Yi ->
reached QG.entry_call start body en ->
exists caller args ls rt,reached QG.entry_call start site caller /\
YJ site f args /\QJ.entry_call caller f args body ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros((D & Parents) & Allowed & Off & Sites)Mark C At.
destruct(Ygb _ _ _ D Parents QG.entry_call start en body C Allowed Off At Mark)
as(p & s & Seen & _ & [Bad|(n & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(Yc9 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;destruct Only as[<-|[]];eauto 8.
Qed.
Definition Y27:=Yh guestFn__mpt_delete_node.
Definition YbXu:=match Y27 with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition Yd6c:=[binding_tail;declaration_tail;declaration_tail;seq_first].
Definition YlSe:=path_mark Yd6c(invokes_name(strlit "_mpt_delete_node_body")).
Definition YcUn(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>
bool_decide(a=strlit "top") &&bool_decide(b=strlit "res") &&bool_decide(c=strlit "go")|_=>false end.
Definition YipO:=match Yh guestFn_mpt_set with DecCall _ _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Example wrapper_single_call:Ybcc YlSe(strlit "_mpt_delete_node")YipO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_single_call:Ybcc YcUn(strlit "_mpt_delete_node_body")YbXu.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_call_route:unique_route Yd6c(invokes_name(strlit "_mpt_delete_node_body"))Y27 YbXu.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QEl.

Module Qka.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpi Qpk QEl QaP QQ.
Definition Ybql {F}(s:state 64 F):=exists key len floor,
Ya s(strlit "key")key /\Ya s(strlit "klen")len /\Ya s(strlit "level")(n2w 0) /\Yxs s key len floor /\floor<=w2n Yy.
Definition YMb:=List.map(fun k=>(strlit k,One))["node";"key";"klen";"level"].
Example delete_wrapper_decl:FLOOKUP Yi(strlit "_mpt_delete_node")=Some(YMb,(Y27,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Yk9b {F}(s:state 64 F)ls rt:
code s=Yi ->YcBb s ->
QJ.entry_call s(strlit "_mpt_delete_node")Y26 Y27 ls rt ->
Ybql(set_locals ls(dec_clock s)).
Proof.
intros C(key & len & floor & Pair & Slice) (vs & Args & Look & Tick).
cbn[Y26 OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root"))as[v|];[|discriminate Args].
change(Some[v;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.

Theorem YgMs {F}(start en:state 64 F):code start=Yi ->
(forall s,reached QG.entry_call start YBp s ->YcBb s) ->
reached QG.entry_call start Y27 en ->Ybql en.
Proof.
intros C Enc At;destruct(Ybmg _ _ _ Y27 start en wrapper_single_call eq_refl C At)
as(s & args & ls & rt & Site & (_ & A) & Enter & ->).
change(Y26=args)in A;subst args.
exact(Yk9b s ls rt(YN _ _ C _ _ Site)(Enc s Site)Enter).
Qed.

Lemma Yhr5 {F}(s t:state 64 F):
code s=Yi ->Ybql s ->
follows_route Yd6c Y27 s YbXu t ->Ybql t.
Proof.
intros C(key & len & floor & K & L & Le & Slice)Path.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & D1 & p3 & st3 & [= <-] & D2 & p4 & st4 & [= <-] & SeqEdge & _ & <-).
destruct(YoS _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:exists key,len,floor;split;[|split;[|split]];try exact Slice;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qka.

Module QaT.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj.
Import Qcq QkP Qaw QhD.
Definition tx_rows:list record_table:=[
Build_record_table 8 20 24 32;Build_record_table 16 20 24 32;
Build_record_table 24 52 56 32;Build_record_table 32 20 24 8;
Build_record_table 40 52 56 8;Build_record_table 48 32 32 8;
Build_record_table 56 20 24 8;Build_record_table 64 52 56 8].
Definition YdSc:prog 64:=Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))).
Definition Yddz:=match tx_rows with[]=>YdSc|r::rs=>YeXS(strlit "ts")r(fold_right(YasW(strlit "ts"))YdSc rs)end.
Example tx_initializer_shape: YaN9=Seq(panLang.Store(YUA(strlit "ts")(n2w 0))(Var Global(strlit "bs")))Yddz.
Proof. reflexivity. Qed.
Lemma YkKm {F}:@YaQU F(strlit "ts")72[]YdSc.
Proof.
intros s t base hp ret M Ts Ptr Al Low Base Limit Run.
destruct(YaB(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u & A & B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _ <-.
exists hp;split;[change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord hp));rewrite FLOOKUP_UPDATE;exact Ptr|].
split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]].
Qed.
Theorem Yh0E {F}:@YaQU F(strlit "ts")72 tx_rows Yddz.
Proof.
assert(C:plan_fields_ok 72 tx_rows=true)by(vm_compute;reflexivity).
unfold tx_rows,Yddz;cbv iota beta zeta.
apply YkzL;[now left|vm_compute;reflexivity|exact(Yif 72 tx_rows C)|
exact(proj1(proj2(proj2(YeRH _ _ _ C))))|].
apply Yh0j;[now left|vm_compute;reflexivity|apply YkKm].
Qed.
End QaT.

Module QafZ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj.
Import Qcq Qaw QhD.
Import QaT QkP QaJ Qav.
Import Parameters.
Theorem YcSU {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp<=w2n Yy ->
evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\exists stop,
Yo t stop /\aligned 3 stop /\w2n hp+72<=w2n stop<=w2n Yy /\
records_in_order t hp(Yaa hp(n2w 72))stop tx_rows.
Proof.
intros M Ptr[Low Fit]E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YaN9,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB first YaN9 s t ret eq_refl E)as(u & Allocate & Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as <-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(w & Args & Arg & ->).
injection Args as <-.
destruct(YdK(set_locals ls(dec_clock s))z(n2w 72)v(proj1 M)Arg Call)
as(base & At & Room & Limit & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At.
unfold Yo in Ptr;rewrite Ptr in At;injection At as <-;specialize(Room Fit).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Mb:mapped bound)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Heap:Yo bound(Yaa hp(n2w 72))).
{ unfold Yo,bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 72))));rewrite Glob,FLOOKUP_UPDATE;reflexivity. }
assert(A:aligned 3(Yaa hp(n2w 72)))by apply aligned_align.
change(w2n(n2w 72:word 64))with 72 in Room.
assert(Binding:FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp)).
{ rewrite(Yao(strlit "ts")YQr(YdQl _(or_introl eq_refl)) (YaN9,bound)
(proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Finish);exact Ts. }
split;[exact Binding|].
rewrite tx_initializer_shape in Finish.
destruct(YcM _ _ _ _ _ _ Finish)as(mid & Store & Tail).
destruct(Ybi _ _ _ _ Store)as(_ & G).
unfold Yo in Heap.
destruct(Yh0E mid t hp(Yaa hp(n2w 72))ret(YP _ _ _ _ Store Mb)
ltac:(rewrite G;exact Ts)ltac:(unfold Yo;rewrite G;exact Heap)A ltac:(lia)Room Limit Tail)
as(stop & H & Al & End & Rows & _).
exists stop;split;[exact H|split;[exact Al|split;[lia|exact Rows]]].
Qed.

 
End QafZ.

Module QDv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qab QafZ QaO QaT QdR Qcq Qav.
Import Qpk QEl QcR Qch QcfB.
Definition setter_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key")|_=>false end.
Example setter_writers_exclusion:forallb(YaE setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_init_exclusion:forallb(YaE setter_site Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdWN {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
setter_site p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT setter_site Yjl setter_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel setter_site setter_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Example setter_call_origins:YAm(QaZ.path_mark YfNC(Ybcf(strlit "_mpt_delete_node")))Yl2(fun f=>bool_decide(f=strlit "mpt_set")).
Proof. vm_compute;split;reflexivity. Qed.
Example setters_are_statements:forallb(YaE(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YaYG {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Yejr st.
Proof.
intros M Base Site;destruct(YdWN start st setter_body M Base eq_refl Site)as(hp & Hp & Low & High & Al).
destruct setter_call_origins as(D & Parents).
destruct(Ygb _ _ _ D Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->].
- match type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>
destruct(Ygcp start u kind args setter_body ls rt(proj1 M)Seen Enter)as(n & K & Bound)end.
exists hp,n;split;[exact Hp|split;[exact High|split;[exact K|change(2*w2n n+4<18446744073709551616);lia]]].
- discriminate No.
Qed.
Theorem YeVY {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBp s ->YcBb s.
Proof. intros M B;apply(Yipv start s(proj1 M));intros;now apply(YaYG start). Qed.
End QDv.

Module Qkd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao QEl Qka QDv QQ.
Import Parameters.
Lemma YjeH {F}(s:state 64 F)args ls rt:
YJ YbXu(strlit "_mpt_delete_node_body")args ->
code s=Yi ->Ybql s ->
QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yh guestFn__mpt_delete_node_body)ls rt ->
Ybql(set_locals ls(dec_clock s)).
Proof.
intros(_ & <-)C(key & len & floor & K & L & Lv & Slice) (vs & Args & Look & Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
destruct(FLOOKUP(locals s)(strlit "node"))as[node|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YMb,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.

Theorem YgLw {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->Ybql en.
Proof.
intros M Base At.
destruct(Ybmg _ _ _(Yh guestFn__mpt_delete_node_body)start en body_single_call eq_refl(proj1 M)At)
as(s & args & ls & rt & Site & Call & Enter & ->).
destruct(Ye9 _ _ _ _ _ _ body_call_route(proj1 M)Site)as(w & Wrapper & Route).
pose proof(YgMs start w(proj1 M) (fun s=>YeVY start s M Base)Wrapper)as Key.
exact(YjeH _ _ _ _ Call(YN _ _(proj1 M)_ _ Site)
(Yhr5 _ _(YN _ _(proj1 M)_ _ Wrapper)Key Route)Enter).
Qed.
End Qkd.

Module QHf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import Qex Qkn QcJ QZ QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Lemma YikQ {F}(start:state 64 F)keys:
code start=Yi ->List.In(strlit "seg")keys ->List.In(strlit "sl")keys ->
YaGs start keys(Ysk true).
Proof.
intros C Is Il s t key len level At W K L Lv Cap E;destruct(W _ Is)as(seg & S);destruct(W _ Il)as(sl & Sl).
pose proof(Ykso start s key level len seg sl C At K Lv L S Sl Cap)as Fits.
exists(level+sl)%w;split;[exact(Yer9 s t level sl Lv Sl E)|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[exact Fits|pose proof(w2n_lt len);lia].
Qed.
Lemma YikM {F}(start:state 64 F)keys:
code start=Yi ->YaGs start keys YaNv.
Proof.
intros C s t key len level At W K L Lv Cap E.
pose proof(YgLx start s level len C At Lv L Cap)as Fit.
destruct(YdH _ _ _ _ _ _ E)as(v & u & Read & Run & ->).
exists(level+n2w 1)%w;split.
- apply(YcI s u(strlit "idx")(strlit "level")_ ltac:(discriminate));exact(Yfxi _ u level(Yav s(strlit "idx")v(strlit "level")level ltac:(discriminate)Lv)Run).
- rewrite Yq by(pose proof(w2n_lt len);lia);lia.
Qed.
Theorem YipK {F}(start:state 64 F):code start=Yi ->YaGs start[]YiH.
Proof.
intros C;unfold YiH,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first
[apply YikS;reflexivity
|apply YikQ;[exact C|cbn;tauto|cbn;tauto]
|apply YikM;exact C
|apply cursor_seq;[reflexivity| |]
|apply YikT
|apply YikP;[unfold Ydqm;repeat split;discriminate|intros;eapply Yhm;eassumption|]
|apply YikL;[unfold Ydqm;repeat split;discriminate|]].
Qed.
End QHf.

Module QaJE.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint allocation_prefix(xs:list(mlstring*N))(tail:prog 64):prog 64:=
match xs with[]=>tail |(key,n)::more=>Seq(Yk2 key n)(allocation_prefix more tail)end.
Fixpoint allocation_result(xs:list(mlstring*N))(hp:word 64)(gs:fmap varname(v 64)):word 64*fmap varname(v 64):=
match xs with[]=>(hp,gs) |(key,n)::more=>
let next:=Yaa hp(n2w n)in allocation_result more next((gs |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp))end.
Definition Yfp4(x:mlstring*N):=negb(bool_decide(fst x=strlit "heap_ptr")) && (snd x <? dimword 64).
Theorem Yc6m {F} xs tail(s t:state 64 F)hp ret:
List.forallb Yfp4 xs=true ->code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(allocation_prefix xs tail,s)=(Some(panSem.Return ret),t) ->
let '(last,gs):=allocation_result xs hp(globals s)in
exists u,globals u=gs /\Yo u last /\w2n hp<=w2n last<=w2n Yy /\code u=Yi /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction xs as[|[key n]xs IH];intros s hp Valid C H Hi E.
- cbn[allocation_result];exists s;repeat apply conj;assumption || reflexivity.
- cbn[List.forallb]in Valid;apply andb_true_iff in Valid as(A & More).
unfold Yfp4 in A;apply andb_true_iff in A as(K & Nn);apply Bool.negb_true_iff in K;apply N.ltb_lt in Nn.
assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst key;discriminate K);change(n<dimword 64)in Nn.
destruct(YaB(Yk2 key n) (allocation_prefix xs tail)s t ret eq_refl E)as(b & Alloc & Rest).
destruct(Yr6 s b key n hp C H Hi Nn Alloc)as(Room & High & Al & G).
set(next:=Yaa hp(n2w n))in *.
assert(Hb:Yo b next).
{ unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
pose proof(IH b next More(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Hb High Rest)as Suf.
cbn[allocation_result];fold next;rewrite <-G;destruct(allocation_result xs next(globals b))as[last gs].
destruct Suf as(u & Gu & Ptr & Range & Code & End);exists u;repeat apply conj;assumption || lia.
Qed.
End QaJE.

Module QaUm.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Definition Yb3Z:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32);(strlit "mpt_nib_scratch",64)].
Definition Ybhq:=match Yh guestFn_mpt_init with Seq _(Seq _(Seq _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition YbKn:=Yk2(strlit "mpt_hash_scratch")40.
Definition YbKo:=Yk2(strlit "mpt_key_scratch")16.
Example mpt_init_phrases:Yh guestFn_mpt_init=allocation_prefix Yb3Z(Seq YbKn(Seq YbKo Ybhq)).
Proof. reflexivity. Qed.
Theorem YjJ8 {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out last,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\Yo t last /\
w2n hp<=w2n out /\w2n out+40<=w2n last<=w2n Yy.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(Yc6m Yb3Z _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result Yb3Z hp(globals s))as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(YaB YbKn _ u t ret eq_refl Tail)as(b & Alloc & Next).
destruct(Yr6 u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(after_hash:=Yaa out(n2w 40))in *.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaB YbKo _ b t ret eq_refl Next)as(z & Key & End).
destruct(Yr6 b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)Ybhq=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbD k _(Ybw k 6)_ Q z t _ Cz End). }
exists out,(Yaa after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yo;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaUm.

Module QiO.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Definition YBP:=discard "mpt_init" [].
Definition YDO:=match YC9 with Seq _(Seq _ p)=>p|_=>panLang.Skip end.
Definition YsQ(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "mpt_init")).
Definition Yctd(f:funname):=negb(bool_decide(f=strlit "main")).
Definition Ychw(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init")|_=>false end.
Example mpt_scratch_checks:
List.forallb(entry_ok(strlit "mpt_hash_scratch")YsQ)(functions guestAst)=true /\
keeps_key(strlit "mpt_hash_scratch")YsQ YDO=true /\
List.forallb(YaE Ychw Yctd)(functions guestAst)=true /\
excludes_site Ychw Yctd YDO=true /\
YjK[]YDO=true /\YhO YDO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc7C {F}(s t:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YBP,s)=(None,t) ->
exists out,w2n hp<=w2n out /\forall observer,
List.forallb(YaE observer writer_family)(functions guestAst)=true ->
forall p u,reached YDO t p u ->observer p=true ->
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\YaG(w2n out+40)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YjJ8(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out & last & Out & Last & Lo & End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_scratch_checks as(Closed & Safe & Ex & Pure & Marks & Writes).
split;[rewrite(proj2(Yam _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(Ym0 YDO _(w2n out+40)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End QiO.

Module Qdj.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFQ.
Definition YcFT(p:prog 64):=transaction_array_mark p || match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_host_input")||bool_decide(f=strlit "nodedb_build")|_=>false end.
Definition YFF(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit
["mem_init";"sha256_init";"keccak_init";"ssz_init";"alloc";"trap_with";"mpt_init";"memzero";"memcpy";"keccak256";"keccak_absorb_block";"keccak_f1600"]).
Example witness_observer_checked:
List.forallb(YaE YcFT YFF)(functions guestAst)=true /\
List.forallb(YaE YcFT writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcIR {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcFT YFF a=true ->
YcFT p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 witness_observer_checked)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Definition YcA {F}(start:state 64 F):=
List.fold_left(fun s p=>snd(evaluate(p,s)))[Yf2;Ymg;YmB;mpt_ssz_start;YBP]
(set_locals FEMPTY(dec_clock start)).
Theorem Ya5o {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YcFT p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaG(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIR Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YcIR Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcIR YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcIR mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YcIR YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7C d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable YcFT(proj2 witness_observer_checked)p u T5 Mark)as(Val & Span).
exists out;split;[|auto].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qdj.

Module QHu.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Example setter_scratch_checks:
List.forallb(YaE setter_site YFF)(functions guestAst)=true /\
List.forallb(YaE setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbbH {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site setter_site YFF a=true ->
setter_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 setter_scratch_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcBc {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached QG.entry_call start p u ->
YbY u Yc3 Yc2 YF /\exists out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaG(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YbbH Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YbbH Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbbH YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbbH mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YbbH YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7C d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable setter_site(proj2 setter_scratch_checks)p u T5 Mark)as(Val & Span).
split;[exact(Yaaj entry a b c M0 Base Mem Sha Sponge p u T3)|exists out;split;[|auto]].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QHu.

Module QHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.
Import QagU Qxy QaxM QTn Qaed.
Import QzW Qbc Qae.
Import QaB Qb1z.
Import QEf Qcp0 Qpi.
Lemma Yh8P {F} (s t:state 64 F)src size dest n dst floor:
code s=Yi ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->
w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(YcYQ src size dest,s)=(None,t) ->
YdA s t(w2n dst)(2*w2n n).
Proof.
intros C N D Fit Room Limit Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & ret & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as <-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst /\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out & Count);exact(proj2(YbuY entry z dst n ret Out Count Fit ltac:(lia)Body)).
Qed.
Theorem YfTo {F} (s t:state 64 F)hp n hashed key src ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->
evaluate(YcPj hashed key src,s)=(Some(panSem.Return ret),t) ->YdA s t(w2n hp)(2*key_words hashed n).
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in *;set(bytes:=2*count)in *.
destruct(YcVy s hashed n L)as(_ & Size);destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & z & u & Args & Look & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as <-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yet in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(YdK _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & Room & Cap & -> & AllocMem & G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp /\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K & Le);destruct(YcVy entry hashed n Le)as(Count & _).
destruct(YaB(YcYQ src(YcVs hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y & Call & End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
pose proof(Yh8P entry y src _(Var Local key)(n2w count)hp(w2n(Yaa hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as DiffMem.
apply return_state in End;subst u;intros a Outside;change(memory y a=memory s a);rewrite DiffMem.
- change(memory z a=memory s a);rewrite AllocMem;reflexivity.
- rewrite W;exact Outside.
Qed.
End QHA.

Module QHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Import QEe QaVQ Qa6w QaCZ.
Import QbyE Qtq QawD.
Import Qbjm QbyF.

Import Qadu QOh.
Import Qag9 Qaha Qan Qpq.
Import QagU Qxy QaxM QTn Qaed.
Import QzW Qbc Qae.
Import QaB Qcp0 Qb1z.
Import QEf ProtectedGlobal Qa2 QAJ.
Import QEX QHA QaL Q3z Qff QbY Qee.
Theorem YcqG {F}(s t:state 64 F)hp n ret st pad frontier out frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->
YbY s st pad frontier ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
w2n out+32<=dimword 64 ->(forall a,cells frame a ->w2n a+8<=w2n hp) ->
YxZ frame st pad out ->holds frame(memory s) ->
evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Code Hp Lim N Fit(St & Pad & As & Ap & Rst & Rpad)Output Room Protect HashOK Own Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YdVO)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq Ybgt YeqC,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya3 _ _ _ _ Secure)as(z & Hash & Rest);exfalso;exact(YfTq z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaB Ybgt _ s t ret eq_refl Secure)as(z & Hash & Enc).
pose proof(YbD _ _(Ybw _ 16)Ybgt key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybl _ Ybgt eq_refl s z None Hash Logic.I);exact N).
assert(OwnZ:holds frame(memory z)).
{ apply(YbmN s z(Var Local(strlit "key"))(Var Local(strlit "klen"))(Var Global(strlit "mpt_hash_scratch"))st pad out n Code St Pad Output N As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)Room Hash);assumption. }
pose proof(YfTo z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Diff.
apply(YaHj z t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact OwnZ].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YfTo s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Diff.
apply(YaHj s t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact Own].
Qed.
End QHB.

Module QYC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Definition YJY(key:word 64)(count:N):footprint:=
fun a=>exists i,i<count /\a=byte_align(key+n2w i)%w.
Definition YeLd(domain:word 64->Prop)(endian:bool)(key:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=YJY key count;holds:=fun m=>forall i,i<count ->exists w,
mem_load_byte m domain endian(key+n2w i)%w=Some w /\w2n w<16|}.
intros m m' Same Bytes i In;destruct(Bytes i In)as(w & Word & Small).
exists w;split;[unfold mem_load_byte;rewrite(Same _(ex_intro _ i(conj In eq_refl)));exact Word|exact Small].
Defined.
Theorem YaN3 {F}(s t:state 64 F)p out key len floor writes:
evaluate(p,s)=(out,t) ->Yxs s key len floor ->
Yva writes(memory s)(memory t) ->Yh8(YJY key(w2n len))writes ->
Yxs t key len floor.
Proof.
intros E(Fit & Bytes)Stores Sep;split;[exact Fit|].
pose proof(Y1c(YeLd(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Stores Sep Bytes)as Framed.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Be & _).
intros i In;destruct(Framed i In)as(w & Word & Small);exists w;split;[unfold Yg7;rewrite Dom,Be;exact Word|exact Small].
Qed.
Lemma YaPE(key len:word 64)floor a:w2n key+w2n len<=floor ->floor<dimword 64 ->
YJY key(w2n len)a ->w2n a<floor.
Proof.
intros Fit Cap(i & B & ->);unfold byte_align;rewrite w2n_align;change(w2n(key+n2w i)%w/8*8<floor).
rewrite Yq by lia;pose proof(N.mul_div_le(w2n key+i)8 ltac:(lia));nia.
Qed.
End QYC.

Module QGW.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Import Qa3R Qa6x.
Import QaL QiC.
Import extra.

Import QbyD Qa7 QCF.
Import QqX QhP.
Import QYC QzW.
Theorem YckW {F} ext(s t:state 64 F)fp sp parent:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Ya s YbF parent ->push_locals s ext ->evaluate(Ysk ext,s)=(None,t) ->
Yva(fun a=>w2n fp<=w2n a)(memory s)(memory t).
Proof.
intros C Sp Fp Range Top Fields E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,YyY in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=Ypx(n2w 40)sp)in *;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:Ya entry(Y6j ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Y6j ext<>key ->Ya s key w ->Ya entry key w)
by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(Par:Ya entry YbF parent)by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]Fs];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct Fs as(seg & len & S & L);exists seg,len;split|destruct Fs as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(YeA2 ext entry u q parent Q Par Inputs Fill)as(ws & (_ & _ & _ & Effect) & Off).
intros a Below;change(memory u a=memory s a);rewrite Effect.
assert(Old:memory entry a=memory s a)by(change(memory z a=memory s a);rewrite Mem;reflexivity).
clear Effect;rewrite Old;generalize(memory s a);induction Off as[|[i w]rest Bound Others IH];intros old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|];[|reflexivity].
subst a;cbn[fst]in Bound;rewrite Yq in Below by(pose proof(w2n_lt sp);lia);lia.
Qed.

Theorem YipJ {F} ext(s t:state 64 F)fp sp parent key len floor:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Ya s YbF parent ->push_locals s ext ->evaluate(Ysk ext,s)=(None,t) ->
floor<=w2n fp ->Yxs s key len floor ->Yxs t key len floor.
Proof.
intros C Sp Fp Order Top Inputs E Ceiling Slice.
eapply(YaN3 s t _ _ key len floor _ E Slice(YckW ext s t fp sp parent C Sp Fp Order Top Inputs E)).
intros a Read;pose proof(YaPE key len floor a(proj1 Slice)ltac:(pose proof(w2n_lt fp);lia)Read);lia.
Qed.
End QGW.

Module QbWd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Definition YirP : exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]).
Lemma Yk5E {F}(s:state 64 F)node idx v:
Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->eval s YirP=Some v ->
v=ValWord(YmR(memory s)node(w2n idx)).
Proof.
intros Nn Ix;set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qtq.slot_address node(w2n idx)))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nn,Ix.
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(Qtq.slot_address node(w2n idx)))).
rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(YmR(memory s)node(w2n idx)));cbn[eval];rewrite A;unfold YmR.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YhOU {F}(s t:state 64 F)q parent node idx:
Ya s(strlit "fr2")q ->Ya s YbF parent ->Ya s(strlit "node")node ->
Ya s(strlit "idx")idx ->evaluate(Yavc(strlit "fr2"),s)=(None,t) ->
Ya t(strlit "node")(YmR(memory t)node(w2n idx)).
Proof.
intros Q Par Nn Ix Run.
destruct(YeAi s q _ _ s t(Yfxj s q parent node idx Q Par Nn Ix)eq_refl Run)
as(u & Loc & _ & _ & Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya3 _ _ _ _ Tail)as(m & Top & More);destruct(Ya3 _ _ _ _ More)as(z & AssignNode & Rest).
destruct(YcU _ _ _ _ Top)as(top & ReadTop & ->).
destruct(YcU _ _ _ _ AssignNode)as(v & Read & ->).
assert(N':Ya(set_var YbF top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
assert(I':Ya(set_var YbF top u)(strlit "idx")idx)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "idx")=Some(ValWord idx));rewrite Loc;exact Ix).
pose proof(Yk5E _ _ _ _ N' I' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(YbnC p eq_refl st t Rest)as Obs;
unfold Ya;rewrite(Ybl(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YfpK {F}(s t:state 64 F)node idx parent sp fp:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Ya s YbF parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->
w2n idx<16 ->w2n node+176<=w2n fp ->evaluate(Ysk false,s)=(None,t) ->
Ya t(strlit "node")(YmR(memory s)node(w2n idx)).
Proof.
intros C Sp Fp Order Top Nn Ix I16 Room E.
assert(Fields:Qe5.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YckW false s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(Qtq.slot_address node(w2n idx))<w2n fp).
{ unfold Qtq.slot_address;rewrite Yq by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:YmR(memory t)node(w2n idx)=YmR(memory s)node(w2n idx))
by(unfold YmR;rewrite Frame by lia;reflexivity).
rewrite <-Cell.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,YyY in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Space & -> & Mem & Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
apply YcI;[discriminate|].
eapply(YhOU entry u(Ypx(n2w 40)p)parent node idx);[| | | |exact Fill];
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Ix].
Qed.
End QbWd.

Module QWG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Definition Ycmx:list(word64*field_source):=
[(n2w 0,field_literal(n2w 2));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "child"))].
Lemma YiGV {F} (s t:state 64 F)base nib nlen child ret:
Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->
Ya s(strlit "child")child ->
evaluate(Yan4 guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 2) /\ memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)Ycmx ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption || reflexivity. }
pose proof(YbEx(strlit "nd")Ycmx s t base ret Base V Run)as W.
unfold Ya in *.
split;[rewrite <-(proj1 WORD_ADD_0 base)at 1|];
match goal with |-memory t ?a=_=>specialize(W a);cbn[Ycmx Yau0 field_value]in W;rewrite Nib,Nlen,Ch in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Import Qa6w QaCZ QaBe.
Import SourceSemantics.
End QWG.

Module QRd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qab QafZ QaO QaT QdR Qcq Qav.
Import Qpk QEl QcR Qch QcfB.
Definition YcYX(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")|_=>false end.
Example node_alloc_writers_exclusion:forallb(YaE YcYX writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example node_alloc_init_exclusion:forallb(YaE YcYX Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YSf {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YcYX p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT YcYX Yjl node_alloc_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel YcYX node_alloc_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Import Qdr QbmO QWG.
End QRd.

Module Qnk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Definition Ygq(live:word 64->Prop)(x:word 64):=x=n2w 0 \/live x.
Definition Ybqm(limit:N)(m:word 64->word_lab 64)(live:word 64->Prop):=forall node,live node ->
let tag:=theWord(m node)in w2n node+32<=limit /\
(tag=n2w 2 ->w2n node+56<=limit /\Ygq live(theWord(m(node+n2w 48)%w))) /\
(tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->w2n node+176<=limit /\
forall i,i<16 ->Ygq live(YmR m node i)).
Definition Yavb:=Ybqm scratchStart.
Lemma YipH m live lo hi:lo<=hi ->Ybqm lo m live ->Ybqm hi m live.
Proof.
intros Le Old node In;destruct(Old _ In)as(Header & Ext & Branch);split;[lia|split].
- intro Tag;destruct(Ext Tag)as(R & Ch);split;[lia|exact Ch].
- intros A B C;destruct(Branch A B C)as(R & Ch);split;[lia|exact Ch].
Qed.
Definition Yf6Z(m m':word 64->word_lab 64):=forall a,w2n a<scratchStart ->
m' a=m a \/m' a=panSem.Word(n2w 0).
Lemma YfEy(m m':word 64->word_lab 64)live a:Yf6Z m m' ->
w2n a<scratchStart ->Ygq live(theWord(m a)) ->Ygq live(theWord(m' a)).
Proof. intros Changes Low Valid;destruct(Changes a Low)as[->| ->];[exact Valid|left;reflexivity]. Qed.
Lemma Yenn m m' live:Yf6Z m m' ->Yavb m live ->Yavb m' live.
Proof.
intros Ch Old node In;destruct(Old node In)as(Room & Ext & Branch);split;[exact Room|].
destruct(Ch node ltac:(lia))as[Tag|Zero].
- rewrite Tag;split.
+ intro E;destruct(Ext E)as(B & Child);split;[exact B|].
apply(YfEy m m' _ _ Ch);[assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia|exact Child].
+ intros N0 N1 N2;destruct(Branch N0 N1 N2)as(B & Kids);split;[exact B|intros i I16].
unfold YmR;apply(YfEy m m' _ _ Ch);[|exact(Kids i I16)].
unfold Qtq.slot_address;assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite Zero;cbn[theWord];split;[discriminate|intro Bad;contradiction].
Qed.


Theorem Yh4Q {F}(s t:state 64 F)live node idx parent sp fp:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->
Ya s YbF parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->
Yavb(memory s)live ->live node ->
let tag:=theWord(memory s node)in tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->
evaluate(Ysk false,s)=(None,t) ->Yavb(memory t)live /\
exists child,Ya t(strlit "node")child /\Ygq live child.
Proof.
intros C Sp Fp(Base & Order)Top Nn Ix I16 Closed Live tag N0 N1 N2 Run.
destruct(Closed node Live)as(_ & _ & Branch);destruct(Branch N0 N1 N2)as(Room & Children).
assert(Fields:Qe5.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YckW false s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply Yenn;[|exact Closed]|exists(YmR(memory s)node(w2n idx));split].
- intros a Low;left;apply Frame;lia.
- exact(YfpK s t node idx parent sp fp C Sp Fp Order Top Nn Ix I16 ltac:(lia)Run).
- exact(Children _ I16).
Qed.
End Qnk.

Module QWW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Import Qab Qnk Qdr QbmO Qat QWG.
Lemma YjQu live(fresh x:word 64):Ygq live x ->Ygq(fun a=>live a \/a=fresh)x.
Proof. unfold Ygq;tauto. Qed.
End QWW.

Module Qo5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Import Qnk Qdr QbmO QWG.
Import Qab QWW Qat Qag QeS.
Import Qqn QaL.
Definition Yexc:list(word64*field_source):=[(n2w 0,field_local(strlit "root_node"));(n2w 8,field_local(strlit "secured"))].
Definition Y6S(base root secured:word64):heap_assertion.
Proof.
refine {| cells:=fun a=>a=base \/a=(base+n2w 8)%w;
holds:=fun m=>m base=panSem.Word root /\m(base+n2w 8)%w=panSem.Word secured|}.
intros m m' Same(R & S);rewrite(Same _(or_introl eq_refl)),(Same _(or_intror eq_refl));auto.
Defined.
Lemma YiZK {F}(s t:state 64 F)base root sec ret:
Ya s(strlit "m")base ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->
evaluate(Yan4 guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->holds(Y6S base root sec)(memory t).
Proof.
intros M R S Run.
assert(V:forall off f,List.In(off,f)Yexc ->exists v,field_value s f=Some(Val v)).
{ intros off f[H|[H|[]]];injection H as <- <-;cbn[field_value];eexists;eassumption. }
pose proof(YbEx(strlit "m")Yexc s t base ret M V Run)as W.
unfold Ya in R,S;split;[rewrite <-(proj1 WORD_ADD_0 base)at 1|];
match goal with |-memory t ?a=_=>specialize(W a);cbn[Yexc Yau0 field_value]in W;rewrite R,S in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YaXg {F}(s t:state 64 F)base root sec ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->
Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->
evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->
YZs s t base 16 ret /\holds(Y6S base root sec)(memory t).
Proof.
intros C Hp Lim Root Sec Run;split.
- apply(YdwO(strlit "m")[strlit "root_node";strlit "secured"]16(Yan4 guestFn_mpt_new));
[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity|exact C|exact Hp|exact Lim|intros k[<-|[<-|[]]];eexists;eassumption|exact Run].
- destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 16)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 16:word64)))(strlit "n")=Some(ValWord(n2w 16:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(ptr & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
apply(YiZK entry u base root sec ret);[| | |exact Tail];unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qo5.

Module QrG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Import Qnk Qdr QbmO QWG.
Import Qab QWW Qat Qag QeS.
Import Qqn QaL.
Import Qo5.
Definition YipN(base:word 64)(live:word 64->Prop)(a:word 64):=
w2n a+8<=w2n base /\exists node,live node /\(a=node \/a=(node+n2w 48)%w \/exists i,i<16 /\a=Qtq.slot_address node i).
Definition Yenq(base:word 64)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YipN base live;holds:=fun m=>Ybqm(w2n base)m live|}.
intros m m' Same Closed node In;destruct(Closed node In)as(Room & Ext & Branch).
assert(Tag:m' node=m node)by(apply Same;split;[lia|exists node;tauto]).
rewrite Tag;split;[exact Room|split].
- intro Kind;destruct(Ext Kind)as(Fit & Child);split;[exact Fit|].
assert(S:m'(node+n2w 48)%w=m(node+n2w 48)%w).
{ apply Same;split;[rewrite Yq by(pose proof(w2n_lt base);lia);lia|exists node;tauto]. } now rewrite S.
- intros N0 N1 N2;destruct(Branch N0 N1 N2)as(Fit & Children);split;[exact Fit|intros i I16].
unfold YmR;rewrite Same;[exact(Children i I16)|split].
+ unfold Qtq.slot_address;rewrite Yq by(pose proof(w2n_lt base);lia);lia.
+ exists node;split;[exact In|right;right;exists i;auto].
Defined.
End QrG.

Module QCa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Definition Yapc:=match setter_body with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YgYr:=match Yapc with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Lemma YaEa {F}(s:state 64 F)v:eval s YgYr=Some v ->exists handle root,
Ya s(strlit "m")handle /\memory s handle=Word root /\v=ValWord root.
Proof.
cbn[YgYr Yapc setter_body Yh guestFn_mpt_set body eval OPT_MMAP].
destruct(FLOOKUP(locals s)(strlit "m"))as[[[m]| |]|]eqn:M;try discriminate.
change((if classical_dec(memaddrs s(m+(n2w 0+n2w 0))%w)then Some(Val(memory s(m+(n2w 0+n2w 0))%w))else None)=Some v ->exists handle root,Ya s(strlit "m")handle /\memory s handle=Word root /\v=ValWord root).
rewrite !(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate;destruct(memory s m)as[root]eqn:R.
intros[= <-];exists m,root;unfold Ya;auto.
Qed.
Lemma Yk8V {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start YBp s ->
exists before handle root,reached QG.entry_call start Yapc before /\
Ya before(strlit "m")handle /\memory before handle=Word root /\memory s=memory before /\Ya s(strlit "root")root.
Proof.
intros C At;assert(Route:unique_route[declaration_tail;seq_first;conditional_yes](Ybcf(strlit "_mpt_delete_node"))Yapc YBp)by(exact(proj2 delete_arm_origin)).
destruct(Ye9 _ _ _ _ _ _ Route C At)as(st & Seen & p & st1 & [= <-] & Decl & p2 & st2 & [= <-] & SeqEdge & p3 & st3 & [= <-] & Cond & _ & <-).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:match goal with Read:eval ?before(panLang.Load _ _)=Some ?v |- _=>destruct(YaEa before v Read)as(handle & root & Handle & Rd & ->)end.
all:eexists;exists handle,root;split;[exact Seen|split;[exact Handle|split;[exact Rd|split;[reflexivity|]]]];
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QCa.

Module QyT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Definition Ygm(out:word 64):=N.max(w2n YF)(w2n out+40).
Lemma YbBv frame out:
(forall a,cells frame a ->Ygm out<=w2n a) ->
YxZ frame Yc3 Yc2 out.
Proof.
intros Above;unfold YxZ,Yh8,YnM;repeat split;intros a Read[Touch _];specialize(Above a Read);unfold Ygm in Above;
change(w2n YF)with 2701132496 in Above;
change(w2n Yc3)with 2701132160 in *;
change(w2n Yc2)with 2701132360 in *;lia.
Qed.
Lemma Yc9e handle root sec hp out:
w2n handle+16<=w2n hp ->Ygm out<=w2n handle ->
owned_below(Y6S handle root sec)hp /\YxZ(Y6S handle root sec)Yc3 Yc2 out.
Proof.
intros Fit Low;pose proof(w2n_lt hp)as Cap;split.
- intros a[->| ->];[lia|rewrite Yq by lia;lia].
- apply YbBv;intros a[->| ->];[lia|rewrite Yq by lia;lia].
Qed.
Lemma Yk9q {F}(s:state 64 F)hp live out:
w2n hp<=w2n Yy ->Ybqm(w2n hp)(memory s)live ->
(forall n,live n ->Ygm out<=w2n n) ->
owned_below(Yenq hp live)hp /\YxZ(Yenq hp live)Yc3 Yc2 out.
Proof.
intros Lim Closed Above;split;[intros a[B _];exact B|apply YbBv].
intros a(End & node & In & [->|[->|(i & I & ->)]]);specialize(Above node In);try exact Above;
destruct(Closed node In)as(Header & _);assert(Cap:w2n Yy+176<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- unfold Qtq.slot_address;rewrite Yq by lia;lia.
Qed.
End QyT.

Module Qbtt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QCa.
Lemma Yk9c {F}(s:state 64 F)ls rt root:
code s=Yi ->YcBb s ->Ya s(strlit "root")root ->
QJ.entry_call s(strlit "_mpt_delete_node")Y26 Y27 ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros C(key & len & floor & Pair & Slice)Root(vs & Args & Look & Tick).
cbn[Y26 OPT_MMAP eval]in Args;rewrite Pair in Args.
rewrite Root in Args.
change(Some[ValWord root;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YjCD {F}(s t:state 64 F)root:
code s=Yi ->Ya s(strlit "node")root ->follows_route Yd6c Y27 s YbXu t ->
memory t=memory s /\Ya t(strlit "node")root.
Proof.
intros C Root Path.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & D1 & p3 & st3 & [= <-] & D2 & p4 & st4 & [= <-] & SeqEdge & _ & <-).
destruct(YoS _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Root].
Qed.
Lemma YhNh {F}(s:state 64 F)args ls rt root:
YJ YbXu(strlit "_mpt_delete_node_body")args ->code s=Yi ->Ybql s ->
Ya s(strlit "node")root ->
QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yh guestFn__mpt_delete_node_body)ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros(_ & <-)C(key & len & floor & K & L & Lv & Slice)Root(vs & Args & Look & Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
rewrite Root in Args.
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YMb,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold Ya;cbn[YMb set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Ykse {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->
exists before handle root,reached QG.entry_call start Yapc before /\
Ya before(strlit "m")handle /\memory before handle=Word root /\memory en=memory before /\Ya en(strlit "node")root.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Ybmg _ _ _(Yh guestFn__mpt_delete_node_body)start en body_single_call eq_refl C At)
as(s & args & ls & rt & Site & Call & Enter & ->).
destruct(Ye9 _ _ _ _ _ _ body_call_route C Site)as(w & Wrapper & Route).
pose proof(YN _ _ C _ _ Wrapper)as Cw.
pose proof(YgMs start w C(fun st=>YeVY start st M Base)Wrapper)as Key.
destruct(Ybmg _ _ _ Y27 start w wrapper_single_call eq_refl C Wrapper)
as(st & ar & ls0 & rt0 & Del & (_ & A) & Pass & ->).
change(Y26=ar)in A;subst ar.
destruct(Yk8V start st C Del)as(before & handle & root & Seen & H & Cell & Mem & R).
pose proof(Yk9c st ls0 rt0 root(YN _ _ C _ _ Del)(YeVY start st M Base Del)R Pass)as W.
destruct(YjCD _ _ root Cw W Route)as(Ms & Nn).
exists before,handle,root;split;[exact Seen|split;[exact H|split;[exact Cell|split]]].
- change(memory s=memory before);rewrite Ms;exact Mem.
- exact(YhNh _ _ _ _ root Call(YN _ _ C _ _ Site)(Yhr5 _ _ Cw Key Route)Nn Enter).
Qed.
End Qbtt.

Module QpS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QyT Qbtt.
Definition YaZ5 {F}(s:state 64 F):=exists hp handle root sec live out,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\Ya s(strlit "m")handle /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp /\Ygm out<=w2n handle /\
(forall n,live n ->Ygm out<=w2n n) /\holds(Y6S handle root sec)(memory s) /\
Ybqm(w2n hp)(memory s)live /\Ygq live root.
Definition YkUM:=path_mark[declaration_tail;seq_first;conditional_yes](Ybcf(strlit "_mpt_delete_node")).
Example setter_binding_path:unique_route[binding_tail]YkUM setter_body Yapc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YksY {F}(start before:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YaZ5 st) ->
reached QG.entry_call start Yapc before ->
exists handle root live,Ya before(strlit "m")handle /\memory before handle=Word root /\
Yavb(memory before)live /\Ygq live root.
Proof.
intros M B Input At;destruct(Ye9 _ _ _ _ _ _ setter_binding_path(proj1 M)At)as(st & Site & p & u & [= <-] & Edge & _ & <-).
destruct(Input st Site)as(hp & handle & root & sec & live & out & Hp & Hm & Out & Room & Low & Nodes & Handle & Closed & Valid).
destruct(YaYG start st M B Site)as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(YcBc start st setter_body M B eq_refl Site)as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcqG entry z hp n val Yc3 Yc2 YF out)as Transfer.
destruct(Yc9e handle root sec hp out Room Low)as(Fh & Ph).
destruct(Yk9q st hp live out Lim Closed Nodes)as(Ft & Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Closed Exec)as TreeZ.
exists handle,root,live;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
split;[exact(proj1 HandZ)|split;[apply(YipH _ _(w2n hp)scratchStart Lim TreeZ)|exact Valid]].
Qed.
Theorem Yksd {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YaZ5 st) ->
reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->
exists root live,Ya en(strlit "node")root /\Yavb(memory en)live /\Ygq live root.
Proof.
intros M B Input At;destruct(Ykse start en M B At)as(st & h & root & Site & H & Cell & Mem & Node).
destruct(YksY start st M B Input Site)as(handle & r & live & H0 & Cell0 & Closed & Valid).
unfold Ya in H0;rewrite H in H0;injection H0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
exists root,live;rewrite Mem;auto.
Qed.
End QpS.

Module QaB8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Definition YfOD : exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]).
Lemma YiGD {F}(s:state 64 F)node v:Ya s(strlit "node")node ->
eval s YfOD=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w)).
Proof.
intro Nn;unfold YfOD;cbn[eval extra.OPT_MMAP];rewrite Nn.
change((if classical_dec(memaddrs s(node+(n2w 48+n2w 0))%w)then Some(Val(memory s(node+(n2w 48+n2w 0))%w))else None)=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w))).
rewrite(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YiGC {F}(s t:state 64 F)q parent node seg len:
Ya s(strlit "fr")q ->Ya s YbF parent ->Ya s(strlit "node")node ->
Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Yavc(strlit "fr"),s)=(None,t) ->
Ya t(strlit "node")(theWord(memory t(node+n2w 48)%w)).
Proof.
intros Q Par Nn Seg Len Run.
destruct(YeAi s q _ _ s t(YfWg s q parent node seg len Q Par Nn Seg Len)eq_refl Run)
as(u & Loc & _ & _ & Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya3 _ _ _ _ Tail)as(m & Top & More);destruct(Ya3 _ _ _ _ More)as(z & AssignNode & Rest).
destruct(YcU _ _ _ _ Top)as(top & ReadTop & ->).
destruct(YcU _ _ _ _ AssignNode)as(v & Read & ->).
assert(N':Ya(set_var YbF top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
pose proof(YiGD _ _ _ N' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(YbnC p eq_refl st t Rest)as Obs;
unfold Ya;rewrite(Ybl(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yeai {F}(s t:state 64 F)node seg len parent sp fp:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Ya s YbF parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->
w2n node+56<=w2n fp ->evaluate(Ysk true,s)=(None,t) ->
Ya t(strlit "node")(theWord(memory s(node+n2w 48)%w)).
Proof.
intros C Sp Fp Order Top Nn Seg Len Room E.
assert(Fields:Qe5.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YckW true s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(node+n2w 48)%w<w2n fp).
{ rewrite Yq by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:theWord(memory t(node+n2w 48)%w)=theWord(memory s(node+n2w 48)%w))
by(rewrite Frame by lia;reflexivity).
rewrite <-Cell.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,YyY in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Space & -> & Mem & Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
apply YcI;[discriminate|].
eapply(YiGC entry u(Ypx(n2w 40)p)parent node seg len);[| | | | |exact Fill];
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Seg|exact Len].
Qed.
End QaB8.

Module QbMZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import byte.
Import QEe QAJ.
Lemma YlTW(addr:word 64)big:get_byte addr(n2w 0)big=n2w 0.
Proof.
unfold get_byte,byte_index;change(dimindex 64 / 8)with 8.
assert(B:w2n addr mod 8<8)by(apply N.mod_lt;lia).
remember(w2n addr mod 8)as j;assert(E:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
destruct E as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];destruct big;reflexivity.
Qed.
Theorem Yeig {F}(s t:state 64 F)p out key len floor:
evaluate(p,s)=(out,t) ->(forall a,memory t a=memory s a \/memory t a=Word(n2w 0)) ->
Yxs s key len floor ->Yxs t key len floor.
Proof.
intros E Change(Fit & Bytes);split;[exact Fit|];intros i In.
destruct(Bytes i In)as(w & Read & Small).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & End & _).
unfold Yals,Yg7,mem_load_byte in *;rewrite Dom,End.
set(addr:=(key+n2w i)%w)in *;destruct(Change(byte_align addr))as[->| ->].
- exists w;auto.
- destruct(memory s(byte_align addr));destruct(classical_dec _)eqn:Check;try discriminate Read.
rewrite YlTW;exists(n2w 0);split;[reflexivity|vm_compute;reflexivity].
Qed.
Theorem Yjis {F}(s t:state 64 F)node key len floor:
code s=Yi ->Ya s(strlit "node")node ->evaluate(YV4,s)=(None,t) ->
Yxs s key len floor ->Yxs t key len floor.
Proof.
intros C Nn E Slice;destruct(YaHV _ _ _ C Nn E)as(_ & Effect).
apply(Yeig s t _ _ key len floor E);[intro a;rewrite Effect;destruct(decide _);auto|exact Slice].
Qed.
End QbMZ.

Module QH8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Import Qnk QaB8 QbMZ.
Theorem Yjiu {F}(s t:state 64 F)live node:code s=Yi ->Ya s(strlit "node")node ->
evaluate(YV4,s)=(None,t) ->Yavb(memory s)live ->Yavb(memory t)live.
Proof.
intros C Nn Run Closed;eapply Yenn;[|exact Closed].
destruct(YaHV _ _ _ C Nn Run)as(_ & Changes);intros a Low;rewrite Changes;destruct(decide _);auto.
Qed.
Theorem Yh4R {F}(s t:state 64 F)live node seg len parent sp fp:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->
Ya s YbF parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->
Yavb(memory s)live ->live node ->theWord(memory s node)=n2w 2 ->
evaluate(Ysk true,s)=(None,t) ->Yavb(memory t)live /\
exists child,Ya t(strlit "node")child /\Ygq live child.
Proof.
intros C Sp Fp(Base & Order)Top Nn Seg Len Closed Live Tag Run.
destruct(Closed node Live)as(_ & Ext & _);destruct(Ext Tag)as(Room & Child).
assert(Fields:Qe5.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YckW true s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply Yenn;[|exact Closed]|exists(theWord(memory s(node+n2w 48)%w));split].
- intros a Low;left;apply Frame;lia.
- exact(Yeai s t node seg len parent sp fp C Sp Fp Order Top Nn Seg Len ltac:(lia)Run).
- exact Child.
Qed.
End QH8.

Module QqS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN QEl Qib Qao Qka.
Definition YKB:=While Yff YiH.
Definition YfUI:=match Yh guestFn__mpt_delete_node_body with Dec _ _ _(Dec _ _ _(Dec _ _ _ p))=>p|_=>panLang.Skip end.
Definition Yerh(p:prog 64):=match p with Seq(Assign Local k _) (If _(Assign Local r _) (Dec name _ _ _))=>
bool_decide(k=strlit "go") &&bool_decide(r=strlit "res") &&bool_decide(name=strlit "k")|_=>false end.
Definition YcPA(p:prog 64):=match p with While _ b=>Yerh b|_=>false end.
Definition YiDa(p:prog 64):=match p with Seq a _=>YcPA a|_=>false end.
Example erase_loop_origins:
YAm YcPA(Yi6 YcPA)Yl2 /\
YeS(Yi6 YcPA)QG.entry_call=[YfUI;YKB] /\
unique_route[declaration_tail;declaration_tail;declaration_tail]YiDa(Yh guestFn__mpt_delete_node_body)YfUI.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YhOn {F}(s:state 64 F):=exists key len level,
Ya s(strlit "key")key /\Ya s(strlit "klen")len /\Ya s(strlit "level")level /\w2n level<=w2n len.
Theorem YgLy {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YKB s ->YhOn s.
Proof.
intros M Base Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(Ygb _ _ _ D P QG.entry_call start s YKB(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(Ye9 _ _ _ _ _ _ Route(proj1 M)At)as(en & Entry & Path).
destruct(YgLw start en M Base Entry)as(key & len & floor & K & L & Lv & _).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists key,len,(n2w 0);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact K|split;[exact L|split;[exact Lv|apply N.le_0_l]]].
- inversion Edge;subst.
assert(Run:evaluate(YiH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YFQ YiH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaH _ _ _ _ At)as Time.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(key & len & level & K & L & Lv & Bound).
assert(Row:reached QG.entry_call start YiH(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
destruct(YipK start(proj1 M) (dec_clock before)s key len level Row ltac:(intros j H;contradiction)K L Lv Bound Run)as(j & J & Cap).
exists key,len,j;split;[unfold Ya;rewrite(Ybl(strlit "key")YiH eq_refl _ _ _ Run I);exact K|].
split;[unfold Ya;rewrite(Ybl(strlit "klen")YiH eq_refl _ _ _ Run I);exact L|exact(conj J Cap)].
Qed.
End QqS.

Module QIi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qe5 Qfx QaC QaP QGW QqX QbP Qs0.
Import ProtectedGlobal Qa2 QaX QhP.
Import alignment.
Definition Yaab {F}(s:state 64 F)fs:=exists hp fp sp res,
YaL s hp fp sp /\YbK hp fp sp /\Ya s YbF(YDu fs) /\Ya s(strlit "res")res /\
deletion_stack(memory s)(w2n sp)fs /\YbtO(memory s)scratchStart fs.
Lemma YirM {F}(s:state 64 F)fs:Yaab s fs ->YbNg s fs scratchStart.
Proof.
intros(hp & fp & sp & res & P & O & T & R & Chain & Layout);exists hp,fp,sp,(w2n sp),res.
split;[exact P|split;[exact O|]];destruct O as(_ & _ & Lo & Ord & _);auto 8.
Qed.
Lemma Yjbl {F}(s:state 64 F):Y7 s ->Yaab(delete_start s)[].
Proof.
intros(hp & fp & sp & P & O);exists hp,fp,sp,(n2w 0);split;[exact P|split;[exact O|]].
split;[reflexivity|split;[reflexivity|split;[exact Logic.I|constructor]]].
Qed.
Lemma YhBl {F} ext(s t:state 64 F)sp q:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) ->evaluate(Ysk ext,s)=(None,t) ->aligned 3 q.
Proof.
intros C Sp Final Run;destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,YyY in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & Fr & Above & Room & -> & Mem & G).
lazymatch type of Fill with evaluate(?b,?entry)=_=>pose proof(YbD _ _(Ybw(strlit "scratch_ptr")0)b ltac:(destruct ext;reflexivity)entry u None(eq_trans Cz C)Fill)as Same end.
change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite Same in Final;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite G,FLOOKUP_UPDATE in Final;injection Final as <-.
unfold Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.
Lemma YfOE {F} ext(s t:state 64 F)fs:mapped s ->Yaab s fs ->
YbML s ext scratchStart ->evaluate(Ysk ext,s)=(None,t) ->
exists q,Yaab t(q::fs).
Proof.
intros M(hp & fp & sp & res & P & O & Top & Res & Chain & Layout)Input Run.
assert(A:Y7 s)by(exists hp,fp,sp;auto).
destruct P as(Hp & Fp & Sp);pose proof O as(_ & _ & Lower & Order & _).
assert(Positive:0<w2n fp)by(change(2952790016<=w2n fp)in Lower;lia).
destruct(YhBi ext s t sp fp fs scratchStart(proj1 M)Sp Fp ltac:(lia)Top Chain Layout Input Run)
as(q & T & G & B & Room & Ch & La).
assert(Al:aligned 3 q)by(eapply(YhBl ext s t sp q(proj1 M)Sp);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Run]).
assert(NewOrder:YbK hp fp q).
{ destruct O as(Lo & Hi & Floor & Le & Cap & Ah & Af & As);unfold YbK;repeat split;try assumption;lia. }
exists q,hp,fp,q,res;split;[unfold YaL;rewrite G,!FLOOKUP_UPDATE;auto|split;[exact NewOrder|split;[exact T|split;[|exact(conj Ch La)]]]].
unfold Ya;rewrite(Ybl(strlit "res")(Ysk ext)ltac:(destruct ext;reflexivity)_ _ _ Run I);exact Res.
Qed.
End QIi.

Module QboK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QaJ QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Lemma Ycnl {F}(s t:state 64 F)fs:Yaab s fs ->
globals t=globals s ->FLOOKUP(locals t)YbF=FLOOKUP(locals s)YbF ->
FLOOKUP(locals t)(strlit "res")=FLOOKUP(locals s)(strlit "res") ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Yaab t fs.
Proof.
intros(hp & fp & sp & res & P & O & Top & Res & Ch & La)Gl T R High.
pose proof O as(_ & _ & Floor & Ord & _);exists hp,fp,sp,res;split;[unfold YaL;rewrite Gl;exact P|split;[exact O|]].
unfold Ya;rewrite T,R;split;[exact Top|split;[exact Res|split]].
- apply(YcCe _ _ _ _ Ch);intros;apply High;lia.
- apply(YdDe _ _ _ _ _ Ch La);intros;apply High;lia.
Qed.
Lemma Yjip {F}(s t:state 64 F)fs node:code s=Yi ->
Ya s(strlit "node")node ->w2n node+32<=scratchStart ->Yaab s fs ->
evaluate(YV4,s)=(None,t) ->Yaab t fs.
Proof.
intros C Nn Room Stack Run;destruct(Yagg s t node C Nn Run)as(Loc & _).
destruct(YaHV s t node C Nn Run)as(Gl & Effect).
apply(Ycnl s t fs Stack Gl);try now rewrite Loc.
intros a High;rewrite Effect;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];subst a;rewrite Yq in High by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Lemma Yloe {F}(s t:state 64 F)fs addr rhs a w:Yaab s fs ->
eval s addr=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n a<scratchStart ->
evaluate(panLang.Store addr rhs,s)=(None,t) ->Yaab t fs.
Proof.
intros Stack A V Low Run;destruct(YbE s t addr rhs a w A V Run)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Run)as(L & G).
apply(Ycnl s t fs Stack G);[rewrite L;reflexivity|rewrite L;reflexivity|intros x High;apply Other;intro Eq;subst;lia].
Qed.
Theorem Yh50 {F}(s t:state 64 F)fs:mapped s ->Yaab s fs ->
evaluate(YciM,s)=(None,t) ->Yaab t fs.
Proof.
intros M(hp & fp & sp & res & P & O & T & R & Ch & La)E.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Result:exists w,Ya t(strlit "res")w)by(eapply Ye4z;[rewrite(proj1 M);exact D|exact E]).
destruct Result as(w & W).
destruct(YqM _ _ _ _ _ E)as(args & pc & ls & sh & v & z & Args & Look & Run & ->).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YgmM entry z hp fp sp v M P O Run)as(next & Rise & P' & O' & High).
exists next,fp,sp,w;split;[exact P'|split;[exact O'|split;[|split;[exact W|split]]]].
- unfold Ya;cbn[set_var set_kvar set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- change(deletion_stack(memory z)(w2n sp)fs);apply(YcCe _ _ _ _ Ch);intros;apply High;destruct O as(_ & _ & _ & Ord & _);lia.
- change(YbtO(memory z)scratchStart fs);apply(YdDe _ _ _ _ _ Ch La);intros;apply High;destruct O as(_ & _ & _ & Ord & _);lia.
Qed.
End QboK.

Module QcTF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ QoF QF0 Qag Qil QqR QJ QaY Qa5 Qkn Qex QcJ Qak Qdf QGo.
Definition YarN {F} root(start:state 64 F)keys p:=forall s t fs,
reached root start p s ->mapped s ->word_locals keys s ->Yaab s fs ->evaluate(p,s)=(None,t) ->
exists gs,Yaab t gs.
Lemma Ygg0 {F}(s:state 64 F)fs k v:k<>YbF ->k<>strlit "res" ->Yaab s fs ->Yaab(set_var k v s)fs.
Proof.
intros A B Stack;apply(Ycnl s _ fs Stack);try reflexivity;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ygg3 {F}(s t:state 64 F)fs k:k<>YbF ->k<>strlit "res" ->Yaab t fs ->Yaab(YcP s t k)fs.
Proof.
intros A B Stack;apply(Ycnl t _ fs Stack);try reflexivity;unfold YcP;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma YjqR {F} root(start:state 64 F)keys a b:
forallb(fun k=>QaP.framed k a)keys=true ->YarN root start keys a ->YarN root start keys b ->YarN root start keys(Seq a b).
Proof.
intros Fr A B s t fs At M W Stack Run;destruct(Ya3 _ _ _ _ Run)as(u & First & Next).
destruct(A s u fs(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))M W Stack First)as(gs & St).
eapply(B u t gs);[eapply reached_child;[exact At|apply seq_right_run,First]|exact(YP _ _ _ _ First M)| |exact St|exact Next].
intros k In;destruct(W k In)as(w & H);exists w;unfold Ya;rewrite(Ybl _ _(proj1(List.forallb_forall _ _)Fr k In)_ _ _ First I);exact H.
Qed.
Lemma YjqI {F} root(start:state 64 F)keys g a b:YarN root start keys a ->YarN root start keys b ->YarN root start keys(If g a b).
Proof.
intros A B s t fs At M W St E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as R;destruct(negb _);[exact(A _ _ _ R M W St E)|exact(B _ _ _ R M W St E)].
Qed.
Lemma layout_decl {F} root(start:state 64 F)keys k sh e q:k<>YbF ->k<>strlit "res" ->
(forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YarN root start(k::keys)q ->YarN root start keys(Dec k sh e q).
Proof.
intros Ne Nr Word Tail s t fs At M Keys St E;destruct(YxH _ _ _ _ _ _ _ _ At E)as(v & z & Read & R & Run & ->).
destruct(Word s v Read)as(w & ->);destruct(Tail _ _ fs R M(Ycd5 _ _ _ _ Keys)(Ygg0 _ fs _ _ Ne Nr St)Run)as(gs & Next).
exists gs;now apply Ygg3.
Qed.
Lemma YjqL {F} root(start:state 64 F)keys k f args q:
k<>YbF ->k<>strlit "res" ->YaVb f=true ->YarN root start(k::keys)q ->
YarN root start keys(DecCall k One f args q).
Proof.
intros Ne Nr Allowed Tail s t fs At M W Stack E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:Run;[destruct res|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
assert(Enter:entry_call s f args pc ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run S T))as Cont.
destruct(Ye4 _ S)as[w ->].
rewrite(proj1 M)in L;pose proof(YNZ f Allowed vs pc ls rt L(set_locals ls(dec_clock s))z _(proj1 M)Run)as Obs.
set(saved:=set_locals(locals s)z).
assert(Chain:Yaab saved fs)by(apply(Ycnl s saved fs Stack);[exact(f_equal snd Obs)|reflexivity|reflexivity|intros;exact(f_equal(fun m=>fst m a)Obs)]).
destruct(Tail _ _ fs Cont(YP _ _ _ _ Run M) (Ycd5 _ _ _ _ W) (Ygg0 saved fs _ _ Ne Nr Chain)Body)as(gs & Next).
exists gs;now apply Ygg3.
Qed.
End QcTF.

Module QJy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QEp Qfe.
Import QboK QoF Qag Qil QqR QJ QaY Qa5 Qkn Qex QcJ Qak Qdf QGo.
Import QbN QcTF Qib Qj1 QF0 QEQ QaF QaJ.
Definition YdrF {F} root(start:state 64 F):=
(forall ext s,reached root start(Ysk ext)s ->YbML s ext scratchStart) /\
(forall s node,reached root start YV4 s ->Ya s(strlit "node")node ->w2n node+32<=scratchStart) /\
(forall off s node,List.In off[160;168] ->reached root start(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)))s ->
Ya s(strlit "node")node ->w2n node+176<=scratchStart).
Lemma YjqM {F} root(start:state 64 F)keys p:Ylk YaVb p=true ->
QaP.framed YbF p=true ->QaP.framed(strlit "res")p=true ->YarN root start keys p.
Proof.
intros Check T R s t fs At M W St E;pose proof(Yf6 _(@YNZ F)_ Check _ _ _(proj1 M)E)as Obs.
exists fs;apply(Ycnl s t fs St);[exact(f_equal snd Obs)|exact(Ybl _ _ T _ _ _ E I)|exact(Ybl _ _ R _ _ _ E I)|intros a _;exact(f_equal(fun m=>fst m a)Obs)].
Qed.
Lemma YjqP {F} root(start:state 64 F)keys e:
(forall(s:state 64 F)v,word_locals keys s ->eval s e=Some v ->exists w,v=ValWord w) ->
YarN root start keys(Assign Local(strlit "res")e).
Proof.
intros Word s t fs At M W(hp & fp & sp & res & P & O & Top & R & Ch & La)E.
destruct(YcU _ _ _ _ E)as(v & Read & ->);destruct(Word s v W Read)as(w & ->).
exists fs,hp,fp,sp,w;split;[exact P|split;[exact O|split;[|split;[|exact(conj Ch La)]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Top|reflexivity].
Qed.
Lemma Ygg8 {F} root(start:state 64 F)keys off:List.In off[160;168] ->List.In(strlit "node")keys ->
YdrF root start ->YarN root start keys(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0))).
Proof.
intros Field Key(_ & _ & Bounds)s t fs At M W St E;destruct(W _ Key)as(node & Nn).
pose proof(Bounds off s node Field At Nn)as Room;exists fs.
apply(Yloe s t fs _(Const(n2w 0)) (node+n2w off)%w(n2w 0)St(Ybc _ _ _ _ Nn)eq_refl);[|exact E].
destruct Field as[<-|[<-|[]]];rewrite Yq by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Theorem Yjhb {F}root(start:state 64 F):YdrF root start ->YarN root start[strlit "node"]YiH.
Proof.
intros Bound;unfold YiH,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first
[lazymatch goal with |-YarN _ _ _(DecCall _ _(strlit "scratch_alloc")_ _)=>
intros s t fs At M W St E;first[destruct(YfOE true s t fs M St(proj1 Bound true s At)E)as(q & New)|destruct(YfOE false s t fs M St(proj1 Bound false s At)E)as(q & New)];exists(q::fs);exact New end
|lazymatch goal with |-YarN _ _ _(panLang.Call _(strlit "node_invalidate")_)=>
intros s t fs At M W St E;destruct(W(strlit "node")ltac:(cbn;tauto))as(node & Nn);exists fs;apply(Yjip s t fs node(proj1 M)Nn(proj1(proj2 Bound)s node At Nn)St E)end
|lazymatch goal with |-YarN _ _ _(panLang.Call _(strlit "_collapse_branch")_)=>
intros s t fs At M W St E;exists fs;exact(Yh50 s t fs M St E)end
|apply(Ygg8 _ _ _ 160);[cbn;tauto|cbn;tauto|exact Bound]
|apply(Ygg8 _ _ _ 168);[cbn;tauto|cbn;tauto|exact Bound]
|apply YjqM;[vm_compute;reflexivity|reflexivity|reflexivity]
|apply YjqP;intros s v W Read;first[injection Read as <-;eexists;reflexivity|destruct(W(strlit "node")ltac:(cbn;tauto))as(w & Word);change(FLOOKUP(locals s)(strlit "node")=Some v)in Read;rewrite Word in Read;injection Read as <-;eexists;reflexivity]
|apply YjqR;[reflexivity| |]
|apply YjqI
|apply layout_decl;[discriminate|discriminate|intros;first[eapply Yhm;eassumption|eapply Yipx;eassumption]|]
|apply YjqL;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
End QJy.

Module QbqN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QEl QdC QcB.
Example delete_body_excludes_writers:forallb(YaE YcUn YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_body_excludes_initializers:forallb(YaE YcUn Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YipA {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->
YB QG.entry_call s lower ->
YcUn p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
apply(YkX YcUn s u p lower delete_body_excludes_writers delete_body_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YgjR {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->Y7 s.
Proof.
intros M B Sites At;destruct(YhG _ M B(YhK _(proj1 M)Sites))as(Standalone & Pairs).
eapply(YipA start s(Yh guestFn__mpt_delete_node_body)0 M B Standalone Pairs eq_refl At);apply N.le_0_l.
Qed.
End QbqN.

Module QFf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt Qnk QH8 QqS Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ QoF QF0 Qag Qil QqR QJ QaY Qa5 Qkn Qex QcJ Qak Qdf QGo.
Import QJy QEQ Qib QHz QbD Qj1 Qh2 QbqN QcB.
Theorem YlEx {F}root(start:state 64 F)g s t:
YdrF root start ->reached root start(While g YiH)s ->mapped s ->
(exists fs,Yaab s fs) ->evaluate(While g YiH,s)=(None,t) ->exists fs,Yaab t fs.
Proof.
intros Bound;revert t;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At M Chain E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On;[|injection E as <-;exact Chain].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start YiH(dec_clock s))by(exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))).
destruct(evaluate(YiH,dec_clock s))as[[v|]u]eqn:Run.
- pose proof(YfQ YiH eq_refl _ _ _ Run)as Ord;destruct v;try contradiction;discriminate E.
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
destruct(YiC9 _ _ Run)as(node & Nn);destruct Chain as(fs & Stack).
assert(Next:exists gs,Yaab u gs).
{ eapply(Yjhb root start Bound _ _ fs Visit M);[intros k[<-|[]];exists node;exact Nn|exact Stack|exact Run]. }
exact(IH(clock u)L u eq_refl t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl))) (YP _ _ _ _ Run M)Next E).
Qed.
Definition YfNE {F}(start:state 64 F):=forall s,
reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->
YdrF(While Yff YiH)(delete_start s).
Theorem YgG2 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->YfNE start ->Yck9 QG.entry_call start.
Proof.
intros M B P Sites s mid At Ms Run Active.
pose proof(YgjR start s M B P At)as A.
destruct(YlEx _ _ Yff(delete_start s)mid(Sites _ At)(reached_root _ _)Ms
(ex_intro _[] (Yjbl s A))Run)as(fs & St).
exists fs;apply YirM,St.
Qed.
End QFf.

Module QJ2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import Qib QaZ Qol QpH QbN QF0.
Import asm.
Definition kind_guard:=Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 0)):exp 64.
Definition YdRc:=If kind_guard(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip.
Lemma YaJ2 {F}(s t:state 64 F)tag:code s=Yi ->Ya s(strlit "k")tag ->
evaluate(YdRc,s)=(None,t) ->tag<>n2w 0 /\t=s.
Proof.
intros C K Run;assert(Q:eval s kind_guard=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(unfold kind_guard;cbn[eval];rewrite K;reflexivity).
unfold YdRc in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Q in Run.
destruct(bool_decide(tag=n2w 0))eqn:B;cbn[bool_decide negb]in Run.
- exfalso;exact(Y8e _ _ _ _ C Run I).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;split;[intro E;subst;discriminate B|reflexivity].
Qed.
Definition YacC:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second].
Definition Y3H:=match YiH with Seq _(If _ _(Dec _ _ _(Seq _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition YfQO(p:prog 64):=match p with If(Cmp asm.Equal(Var Local k)(panLang.Const _))(Seq(Assign Local r(Var Local n))_) (If _ _ _) =>
bool_decide(k=strlit "k") &&bool_decide(r=strlit "res") &&bool_decide(n=strlit "node")|_=>false end.
Example YeBx:unique_route YacC YfQO YiH Y3H.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcAM {F}a b(s t:state 64 F):a<>b ->child_run(Seq a b)s b t ->evaluate(a,s)=(None,t).
Proof. intros Ne Edge;inversion Edge;subst;congruence || assumption. Qed.
Lemma YbYf {F}g a b(s t:state 64 F):a<>b ->child_run(If g a b)s b t ->t=s /\eval s g=Some(ValWord(n2w 0)).
Proof.
intros Ne Edge;inversion Edge;subst;split;[reflexivity|].
match goal with E:(if negb(bool_decide(?w=n2w 0))then _ else _)=_ |- _=>
destruct(bool_decide(w=n2w 0))eqn:B in E;[apply bool_decide_spec in B;subst;assumption|cbn in E;contradiction]end.
Qed.
Definition Yavi {F}(s:state 64 F)tag:=set_var(strlit "k")(ValWord tag)(set_var(strlit "go")(ValWord(n2w 0))s).
Theorem YbqF {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->
follows_route YacC YiH s Y3H t ->
let tag:=theWord(memory s node)in node<>n2w 0 /\tag<>n2w 0 /\evaluate(YV4,Yavi s tag)=(None,t).
Proof.
intros C Nn Path tag;destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & E4 & p5 & u5 & [= <-] & E5 & _ & <-).
apply YcAM in E1;[|discriminate];destruct(YcU _ _ _ _ E1)as(v & [= <-] & ->).
apply YbYf in E2;[|discriminate];destruct E2 as(-> & Non).
assert(Ne:node<>n2w 0).
{ intro Z;subst node;cbn[eval]in Non.
change(FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 0))s))(strlit "node")=Some(ValWord(n2w 0)))in Nn;rewrite Nn in Non;discriminate. }
apply YcAM in E4;[|discriminate];apply YcAM in E5;[|discriminate].
inversion E3;subst.
set(before:=set_var(strlit "go")(ValWord(n2w 0))s)in *.
assert(N0:Ya before(strlit "node")node)by exact Nn.
assert(Cell:memory before(node+n2w 0)%w=Word tag).
{ rewrite(proj1 WORD_ADD_0);change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity. }
pose proof(Yyq before node 0 tag val N0 Cell H5)as ->.
change(evaluate(YdRc,Yavi s tag)=(None,u4))in E4.
destruct(YaJ2(Yavi s tag)u4 tag C ltac:(reflexivity)E4)as(Nonzero & ->);auto.
Qed.
End QJ2.

Module QKn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QJ2 QbMZ QH8.
Lemma YbqG {F}(s:state 64 F)tag k w:k<>strlit "k" ->k<>strlit "go" ->
Ya s k w ->Ya(Yavi s tag)k w.
Proof. intros A B W;unfold Yavi,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact W. Qed.
Theorem YcWq {F}(s t:state 64 F)live node key len floor:
code s=Yi ->Ya s(strlit "node")node ->Ygq live node ->Yavb(memory s)live ->
Yxs s key len floor ->follows_route YacC YiH s Y3H t ->
let tag:=theWord(memory s node)in live node /\tag<>n2w 0 /\Ya t(strlit "node")node /\Ya t(strlit "k")tag /\
theWord(memory t node)=tag /\Yavb(memory t)live /\Yxs t key len floor /\globals t=globals s /\
(forall k w,k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya t k w).
Proof.
intros C Nn Live Closed Slice Path tag;destruct(YbqF _ _ _ C Nn Path)as(Non & Good & Run).
set(pre:=Yavi s tag)in *.
assert(Node:Ya pre(strlit "node")node)by exact Nn.
destruct(Yagg pre t node C Node Run)as(Loc & _).
destruct(YaHV pre t node C Node Run)as(Gl & Changes).
assert(Same:memory t node=memory pre node).
{ rewrite Changes;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];rewrite <-(proj1 WORD_ADD_0 node)in Eq at 2;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
destruct Live as[Z|Live];[contradiction|];split;[exact Live|split;[exact Good|split;[unfold Ya;rewrite Loc;exact Node|split;[unfold Ya;rewrite Loc;reflexivity|]]]].
split;[rewrite Same;reflexivity|split;[exact(Yjiu pre t live node C Node Run Closed)|split;[exact(Yjis pre t node key len floor C Node Run Slice)|split;[exact Gl|]]]].
intros k w A B W;unfold Ya;rewrite Loc;exact(YbqG s tag k w A B W).
Qed.
End QKn.

Module QKf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN QEl Qib Qao Qka.
Import QqS.
Fixpoint branch_framed(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_second::rest,Seq a b=>framed key a &&branch_framed key rest b
|declaration_tail::rest,Dec k _ _ b=>negb(bool_decide(key=k)) &&branch_framed key rest b
|conditional_no::rest,If _ _ b=>branch_framed key rest b
|_,_=>false end.
Lemma YdkD {F} ds p goal key(s t:state 64 F):branch_framed key ds p=true ->
follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Safe Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
destruct d,p;try discriminate Safe;injection Child as <-;
try(apply andb_true_iff in Safe as(Keep & Safe));rewrite(IH _ _ Safe Steps);
inversion Edge;subst;try reflexivity.
+ eapply(Ybl _ _ Keep);[eassumption|exact Logic.I].
+ cbn[set_var set_locals locals];apply Y0p;exact Keep.
Qed.
Definition YcJL:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second;conditional_no;conditional_no;conditional_no].
Example reached_branch_path:
Ypz Yerh YKB /\unique_route YcJL YezF YiH YaNv.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgLv {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YaNv s ->exists key len level,
Ya s(strlit "key")key /\Ya s(strlit "klen")len /\Ya s(strlit "level")level /\w2n level<w2n len.
Proof.
intros M B Site;destruct reached_branch_path as(Parent & Route).
destruct(Ye9 _ _ _ _ _ _ Route(proj1 M)Site)as(row & Seen & Path).
destruct(Yks _ _ _ _ _ Parent(proj1 M)Seen eq_refl)as(head & Loop & Edge).
destruct(YgLy start head M B Loop)as(key & len & lev & K & L & Lv & Cap).
assert(Same:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(K':Ya s(strlit "key")key)by(unfold Ya;rewrite(YdkD YcJL YiH YaNv(strlit "key")_ _ eq_refl Path),Same;exact K).
assert(L':Ya s(strlit "klen")len)by(unfold Ya;rewrite(YdkD YcJL YiH YaNv(strlit "klen")_ _ eq_refl Path),Same;exact L).
assert(V':Ya s(strlit "level")lev)by(unfold Ya;rewrite(YdkD YcJL YiH YaNv(strlit "level")_ _ eq_refl Path),Same;exact Lv).
exists key,len,lev;repeat split;try assumption;exact(YgLx start s lev len(proj1 M)Site V' L' Cap).
Qed.
End QKf.

Module QKq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqS QqX QaZ Qxy Qib.
Definition Yajm {F}(s:state 64 F):=exists live node key len floor,
Ya s(strlit "node")node /\Ygq live node /\Yavb(memory s)live /\
Ya s(strlit "key")key /\Ya s(strlit "klen")len /\Yxs s key len floor /\floor<=scratchStart.
Lemma YcNl {F}(s t:state 64 F)rest target:
follows_route(YacC++rest)YiH s target t ->
exists u,follows_route YacC YiH s Y3H u /\follows_route rest Y3H u target t.
Proof.
intros(p & u & [= <-] & A & p2 & u2 & [= <-] & B & p3 & u3 & [= <-] & C & p4 & u4 & [= <-] & D & p5 & u5 & [= <-] & E & Tail).
exists u5;split;[|exact Tail];do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
Lemma YbD1 {F}(s t:state 64 F)a b tag i:
Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s b t ->a<>b ->
tag<>n2w i /\t=s.
Proof.
intros K Edge Diff;destruct(YbYf _ _ _ _ _ Diff Edge)as(-> & Test);split;[|reflexivity].
intro Eq;subst tag;cbn[eval]in Test;rewrite K in Test;cbn[ValWord asm.word_cmp]in Test;rewrite bool_decide_eq_true_2 in Test by reflexivity;discriminate.
Qed.
Example branch_push_from_index:unique_route[declaration_tail]
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end)
YaNv(Ysk false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhPc {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached QG.entry_call start YiH s ->Yajm s) ->
reached QG.entry_call start(Ysk false)st ->YbML st false scratchStart.
Proof.
intros M Start Inputs At;destruct(Ye9 _ _ _ _ _ _ branch_push_from_index(proj1 M)At)as(idx & Site & p & en & [= <-] & Decl & _ & <-).
destruct(Ye9 _ _ _ _ _ _(proj2 reached_branch_path) (proj1 M)Site)as(row & Seen & Path).
destruct(Inputs row Seen)as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling).
destruct(YcNl row idx[conditional_no;conditional_no;conditional_no]YaNv Path)as(d & Prefix & Tail).
destruct(YcWq row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
destruct(YbD1 _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf & ->).
destruct(YbD1 _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt & ->).
apply YbYf in E3;[|discriminate];destruct E3 as(-> & _).
destruct(Tree node Member)as(_ & _ & Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room & _).
destruct(YgLv start d M Start Site)as(k & n & lv & Ks & Ls & Level & Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as <-;rewrite Len in Ls;injection Ls as <-.
inversion Decl;subst;eapply(Yfw7 _ key lv(w2n len)node scratchStart);[exact Key|exact Level|exact Nd|exact(proj2 KeySlice)|exact Strict|exact Room|eassumption].
Qed.
End QKq.

Module QKG.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Definition Ydue(p:prog 64):=match p with panLang.Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "node_invalidate") &&bool_decide(k=strlit "node")|_=>false end.
Definition Ydsu(p:prog 64):=match p with Seq a b=>Ydue a &&YfQO b|_=>false end.
Definition YeNB(p:prog 64):=Yi6 Ydue p && negb(Ydsu p).
Definition YfOC(f:funname):=List.existsb(fun n=>bool_decide(f=n))(List.map strlit
["_collapse_branch";"alloc";"common_prefix_length";"memcpy";"memeq";"min";"mpt_fail";"nibbles_concat";"node_invalidate";"node_new_ext";"node_new_leaf";"scratch_alloc";"trap_with"]).
Example descent_callee_exclusion:forallb(YaE YeNB YfOC)(functions guestAst)=true /\
excludes_site YeNB YfOC YKB=true.
Proof. vm_compute;split;reflexivity. Qed.
Example invalidate_origins:YAm Ydue(Yi6 Ydue)Yl2 /\
YeS Ydsu QG.entry_call=[Seq YV4 Y3H].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YgEM:=[seq_second;conditional_no;declaration_tail;seq_second].
Example invalidate_parent_route:unique_route YgEM Ydsu YiH(Seq YV4 Y3H).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yjir {F}(start head st:state 64 F)node:
code start=Yi ->reached QG.entry_call start YKB head ->
(forall row,reached QG.entry_call start YiH row ->Yajm row) ->
reached YKB head YV4 st ->Ya st(strlit "node")node ->w2n node+32<=scratchStart.
Proof.
intros C Loop Inputs Site Nn;pose proof(YN _ _ C _ _ Loop)as Ch.
destruct invalidate_origins as((D & P) & Only).
destruct(Ygb _ _ _ D P YKB head st YV4 Ch eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(YaT _ _(proj1 descent_callee_exclusion)YKB head p before Ch(proj2 descent_callee_exclusion)At)as No.
unfold YeNB in No;rewrite Marked in No;destruct(Ydsu p)eqn:Which;[|discriminate No].
assert(Global:reached QG.entry_call start p before)by(eapply Yn;[exact Loop|exact At]).
pose proof(Yc9 _ _ _ _ _ C Global Which)as I;rewrite Only in I;destruct I as[<-|[]].
assert(Same:st=before)by(inversion Edge;subst;reflexivity);subst st.
destruct(Ye9 _ _ _ _ _ _ invalidate_parent_route C Global)as(row & Seen & Path).
destruct(Inputs row Seen)as(live & n & key & len & floor & N & Cut & Tree & _).
unfold Ya in Nn;rewrite(YdkD YgEM YiH _(strlit "node")_ _ eq_refl Path),N in Nn;injection Nn as <-.
destruct Cut as[->|In];[vm_compute;discriminate|exact(proj1(Tree n In))].
Qed.
End QKG.

Module QKx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqS QqX QaZ Qxy Qib.
Import QKq QF1 Q89.
Definition YduA:=[conditional_no;conditional_yes;declaration_tail;declaration_tail;binding_tail;conditional_no].
Example ext_row_route:unique_route(YacC++YduA)YduI YiH(Ysk true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfCh {F}(s t:state 64 F)a b tag i:
Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s a t ->a<>b ->
tag=n2w i /\t=s.
Proof.
intros K Edge Ne;assert(Q:eval s(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))=Some(ValWord(if bool_decide(tag=n2w i)then n2w 1 else n2w 0)))by(cbn[eval];rewrite K;reflexivity).
inversion Edge;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |- _=>first[rewrite Q in H;injection H as <-|fail 1]end.
destruct(bool_decide(tag=n2w i))eqn:D;[apply bool_decide_spec in D;exact D|congruence || (cbn in *;congruence)].
Qed.
Theorem YiHM {F}(start st:state 64 F):mapped start ->
(forall s,reached QG.entry_call start YiH s ->Yajm s) ->
reached QG.entry_call start(Ysk true)st ->YbML st true scratchStart.
Proof.
intros M Inputs At;destruct(Ye9 _ _ _ _ _ _ ext_row_route(proj1 M)At)as(row & Seen & Path).
destruct(Inputs row Seen)as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling).
destruct(YcNl row st YduA _ Path)as(d & Prefix & Tail).
destruct(YcWq row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & D1 & p4 & u4 & [= <-] & D2 & p5 & u5 & [= <-] & Bind & p6 & u6 & [= <-] & Cond & _ & <-).
destruct(YbD1 _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_ & ->).
destruct(YfCh _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt & ->).
destruct(Tree node Member)as(_ & Ext & _);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room & _).
assert(DispatchCode:code d=Yi).
{ unfold YacC in Prefix;destruct Prefix as(b & v1 & _ & P1 & b2 & v2 & _ & P2 & b3 & v3 & _ & P3 & b4 & v4 & _ & P4 & b5 & v5 & _ & P5 & _ & <-).
exact(Ye5 _ _ _ _(Ye5 _ _ _ _(Ye5 _ _ _ _(Ye5 _ _ _ _(Ye5 _ _ _ _(YN _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yi)by(exact(Ye5 _ _ _ _(Ye5 _ _ _ _ DispatchCode D1)D2)).
destruct(YoS _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)
as(b & ls & rt & val & z & _ & _ & ->).
apply YbYf in Cond;[|discriminate];destruct Cond as(-> & _).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in
destruct(Ye4 v(eq_sym Sh))as(w & ->);clear Sh end.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd|split;[exact Room|]].
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QKx.

Module QKH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqS QqX QaZ Qxy Qib.
Import QKq QaJ.
Definition clear_cell off:=panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)).
Definition clear_tail:=Seq(clear_cell 160)(Seq(clear_cell 168)YciM).
Definition clear_mark(off:N)(p:prog 64):=match p with panLang.Store(Op asm.Add[Var Local k;Const n])(Const z)=>
bool_decide(k=strlit "node") &&bool_decide(n=n2w off) &&bool_decide(z=n2w 0)|_=>false end.
Definition Yh3X(p:prog 64):=match p with Seq a(Seq b _) =>clear_mark 160 a &&clear_mark 168 b|_=>false end.
Definition YfD1:=[conditional_no;conditional_no;conditional_yes;conditional_no].
Example clear_pair_route:unique_route(YacC++YfD1)Yh3X YiH clear_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example clear_sites:unique_route[seq_first](clear_mark 160)clear_tail(clear_cell 160) /\
unique_route[seq_second;seq_first](clear_mark 168)clear_tail(clear_cell 168).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yi7G {F}g a b(s t:state 64 F)p:child_run(If g a b)s p t ->s=t.
Proof. inversion 1;reflexivity. Qed.
Lemma YfEg {F}(start s:state 64 F):code start=Yi ->
(forall row,reached QG.entry_call start YiH row ->Yajm row) ->
reached QG.entry_call start clear_tail s ->exists node,Ya s(strlit "node")node /\w2n node+176<=scratchStart.
Proof.
intros C Inputs Site;destruct(Ye9 _ _ _ _ _ _ clear_pair_route C Site)as(row & Seen & Path).
destruct(YcNl row s YfD1 _ Path)as(d & Prefix & Tail).
destruct(Inputs row Seen)as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Cap).
destruct(YcWq row d live node key len floor(YN _ _ C _ _ Seen)Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & _).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & E4 & _ & <-).
destruct(YbD1 _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf & ->).
destruct(YbD1 _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt & ->).
apply Yi7G in E3,E4;subst u3 u4.
destruct(Tree node Member)as(_ & _ & Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room & _);exists node;auto.
Qed.
Theorem Yh4i {F}(start s:state 64 F)off node:code start=Yi ->
(forall row,reached QG.entry_call start YiH row ->Yajm row) ->List.In off[160;168] ->
reached QG.entry_call start(clear_cell off)s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart.
Proof.
intros C Inputs[<-|[<-|[]]]Site Nn.
- destruct(Ye9 _ _ _ _ _ _(proj1 clear_sites)C Site)as(pre & At & p & u & [= <-] & Edge & _ & <-).
destruct(YfEg start pre C Inputs At)as(n & N & Room);inversion Edge;subst;unfold Ya in Nn;rewrite N in Nn;now injection Nn as <-.
- destruct(Ye9 _ _ _ _ _ _(proj2 clear_sites)C Site)as(pre & At & p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & _ & <-).
apply YcAM in E1;[|discriminate];destruct(Ybi _ _ _ _ E1)as(Loc & _).
destruct(YfEg start pre C Inputs At)as(n & N & Room);inversion E2;subst;unfold Ya in Nn;rewrite Loc,N in Nn;now injection Nn as <-.
Qed.
End QKH.

Module QJN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QboK QaJ QoF QF0 Qag Qil QqR QJ QaY Qkn Qex QcJ Qak Qdf QGo.
Import QJy Qbtt QbN Qib Qj1 Qh2 Qa5 QEQ QFf QbqN QcB.
Lemma Ygs2 {F}(s t:state 64 F):Ya s(strlit "node")(n2w 0) ->evaluate(YiH,s)=(None,t) ->
t=set_var(strlit "res")(ValWord(n2w 0))(set_var(strlit "go")(ValWord(n2w 0))s).
Proof.
intros Null Run;rewrite erase_reset_site in Run;destruct(Ya3 _ _ _ _ Run)as(mid & Reset & Tail).
destruct(YcU _ _ _ _ Reset)as(v & [= <-] & ->).
unfold YaVc in Tail;cbn[YiH outer_step first_loop Yh guestFn__mpt_delete_node_body body]in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail.
change(Ya(set_var(strlit "go")(ValWord(n2w 0))s)(strlit "node")(n2w 0))in Null.
rewrite Null in Tail.
change(evaluate(Assign Local(strlit "res")(Const(n2w 0)),set_var(strlit "go")(ValWord(n2w 0))s)=(None,t))in Tail.
destruct(YcU _ _ _ _ Tail)as(v & [= <-] & ->);reflexivity.
Qed.
End QJN.

Module QKI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN QEl Qib Qao Qka.
Import Qpk QKf QKq QpS QqS QDv.
Definition Ydgx {F}(s:state 64 F):=exists w,eval s Yff=Some(ValWord w) /\w<>n2w 0.
Definition Ye3n {F}(start:state 64 F):=forall s t,reached QG.entry_call start YiH s ->
Yajm s ->evaluate(YiH,s)=(None,t) ->Ydgx t ->Yajm t.
Theorem YkrG {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YaZ5 st) ->Ye3n start ->
reached QG.entry_call start YKB s ->Ydgx s ->Yajm s.
Proof.
intros M Base Trees Step Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site -> Active.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(Ygb _ _ _ D P QG.entry_call start s YKB(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(Ye9 _ _ _ _ _ _ Route(proj1 M)At)as(en & Entry & Path).
destruct(Yksd start en M Base Trees Entry)as(node & live & Nd & Closed & Valid).
destruct(YgLw start en M Base Entry)as(key & len & floor & K & L & Lv & Slice & Cap).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists live,node,key,len,floor;split;[exact Nd|split;[exact Valid|split;[exact Closed|split;[exact K|split;[exact L|exact(conj Slice Cap)]]]]].
- inversion Edge;subst.
assert(Run:evaluate(YiH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YFQ YiH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaH _ _ _ _ At)as Time.
assert(Old:Ydgx before)by(exists w;auto).
pose proof(IH(clock start-clock before)ltac:(lia)before At eq_refl Old)as Ready.
assert(Row:reached QG.entry_call start YiH(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
exact(Step _ _ Row Ready Run Active).
Qed.
Theorem Yksf {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YaZ5 st) ->Ye3n start ->
reached QG.entry_call start YiH s ->Yajm s.
Proof.
intros M B Trees Step At;destruct(Yks _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head & Site & Edge).
inversion Edge;subst;apply(YkrG start head M B Trees Step Site);exists w;auto.
Qed.
End QKI.

Module QaVS.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Theorem Ygj1 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached QG.entry_call start YiH s ->Yajm s) ->YfNE start.
Proof.
intros M B Rows body At;destruct(YiBN _ _ body At)as(Visit & _).
split;[intros ext s Push;assert(G:reached QG.entry_call start(Ysk ext)s)by(eapply Yn;[exact Visit|exact Push]);
destruct ext;[exact(YiHM start s M Rows G)|exact(YhPc start s M B Rows G)]|split].
- intros s n Inv Node;exact(Yjir start(delete_start body)s n(proj1 M)Visit Rows Inv Node).
- intros off s n Member Seen Node;apply(Yh4i start s off n(proj1 M)Rows Member);[eapply Yn;[exact Visit|exact Seen]|exact Node].
Qed.
End QaVS.

Module QcCd.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Definition Yk5j {F}(ext:bool)(s:state 64 F)(node:word 64):Prop:=
let tag:=theWord(memory s node)in if ext then
(exists seg sl,Ya s(strlit "seg")seg /\Ya s(strlit "sl")sl) /\tag=n2w 2
else(exists idx,Ya s(strlit "idx")idx /\w2n idx<16) /\tag<>n2w 0 /\tag<>n2w 1 /\tag<>n2w 2.
Theorem YgIV {F} ext(s t:state 64 F)live node key len floor parent:
code s=Yi ->Y7 s ->Ya s YbF parent ->
Ya s(strlit "node")node ->live node ->Yavb(memory s)live ->
Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Yxs s key len floor ->
floor<=scratchStart ->Yk5j ext s node ->evaluate(Ysk ext,s)=(None,t) ->
Yajm t.
Proof.
intros C(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Order & _)Top Nd Member Closed K L Slice Cap Select Run.
assert(Fields:Qe5.push_locals s ext).
{ split;[now exists node|destruct ext;cbn in Select|-*;[exact(proj1 Select)|destruct Select as((i & Ix & _) & _);now exists i]]. }
pose proof(YipJ ext s t fp sp parent key len floor C Sp Fp Order Top Fields Run ltac:(lia)Slice)as KeyFrame.
assert(Post:Yavb(memory t)live /\ exists child,Ya t(strlit "node")child /\Ygq live child).
{ destruct ext.
- destruct Select as((seg & sl & Seg & Sl) & Tag).
exact(Yh4R s t live node seg sl parent sp fp C Sp Fp(conj Low Order)Top Nd Seg Sl Closed Member Tag Run).
- destruct Select as((idx & Ix & Strict) & N0 & N1 & N2).
exact(Yh4Q s t live node idx parent sp fp C Sp Fp(conj Low Order)Top Nd Ix Strict Closed Member N0 N1 N2 Run). }
destruct Post as(Tree & child & Child & Valid);exists live,child,key,len,floor;repeat first[exact Child|exact Valid|exact Tree|exact KeyFrame|exact Cap|split].
- unfold Ya;rewrite(Ybl(strlit "key")(Ysk ext)ltac:(destruct ext;reflexivity)s t None Run I);exact K.
- unfold Ya;rewrite(Ybl(strlit "klen")(Ysk ext)ltac:(destruct ext;reflexivity)s t None Run I);exact L.
Qed.
End QcCd.

Module QcTG.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import Qoe QKx.
Theorem Yksg {F}(start s:state 64 F):mapped start ->
reached QG.entry_call start YKB s ->YH3 s YbF=Some One.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(Ygb _ _ _ D P QG.entry_call start s YKB(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(Ye9 _ _ _ _ _ _ Route(proj1 M)At)as(en & Entry & Path).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
unfold YH3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some(shape_of val)=Some One);f_equal;symmetry;assumption.
- inversion Edge;subst.
assert(Run:evaluate(YiH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YFQ YiH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaH _ _ _ _ At)as Time.
rewrite(YaKV YbF YiH eq_refl _ _ None Run I).
exact(IH(clock start-clock before)ltac:(lia)before At eq_refl).
Qed.
Theorem YktB {F}(start s:state 64 F):mapped start ->
reached QG.entry_call start YiH s ->exists w,Ya s YbF w.
Proof.
intros M At;destruct(Yks _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head & Site & Edge).
pose proof(Yksg start head M Site)as S;inversion Edge;subst;unfold YH3 in S.
destruct(FLOOKUP(locals head)YbF)as[v|]eqn:L;[|discriminate];injection S as Sh.
destruct(Ye4 v Sh)as[parent ->];exists parent;exact L.
Qed.
End QcTG.

Module QcCe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Import QaZ QaP.
Import Qbz.
Fixpoint conditional_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&conditional_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&conditional_slot_route key rest b
|conditional_yes::rest,If _ a _=>conditional_slot_route key rest a
|conditional_no::rest,If _ _ b=>conditional_slot_route key rest b
|_,_=>false end.
Theorem Yh72 {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
conditional_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Ye5 _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first[apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(Ybl _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn[set_var set_locals locals];apply Y0p;exact Safe.
+ destruct(YoS _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc & ls & rt & val & z & _ & _ & ->).
cbn[set_var set_locals locals];apply Y0p;exact Safe.
Qed.
End QcCe.

Module QaAw.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import Qoe QKx.
Import QcTG QcCe QF1.
Definition Yc27 ext:=if ext:bool then YacC++YduA else YcJL++[declaration_tail].
Definition YeUv ext:=if ext:bool then YduI else
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end).
Lemma Ygcm ext:unique_route(Yc27 ext)(YeUv ext)YiH(Ysk ext).
Proof. destruct ext;vm_compute;repeat split;reflexivity. Qed.
Theorem YdO9 {F}(start s:state 64 F)ext:mapped start ->
reached QG.entry_call start(Ysk ext)s ->exists parent,Ya s YbF parent.
Proof.
intros M At;destruct(Ye9 _ _ _ _ _ _(Ygcm ext) (proj1 M)At)as(row & Seen & Path).
destruct(YktB start row M Seen)as(parent & Word);exists parent;unfold Ya.
rewrite(Yh72 _ _ _ _ YbF _ _(Ygcm ext)ltac:(destruct ext;reflexivity)
(YN _ _(proj1 M)_ _ Seen)Path);exact Word.
Qed.
End QaAw.

Module QaBf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QEl QdC QcB.
Import Qe5.
Definition YcNQ(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "fr") ||bool_decide(k=strlit "fr2")) &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example delete_push_excludes_writers:forallb(YaE YcNQ YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_push_excludes_initializers:forallb(YaE YcNQ Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcNT {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->
YB QG.entry_call s lower ->
YcNQ p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
apply(YkX YcNQ s u p lower delete_push_excludes_writers delete_push_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YgLz {F}(start s:state 64 F)ext:mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start(Ysk ext)s ->Y7 s.
Proof.
intros M B Sites At;destruct(YhG _ M B(YhK _(proj1 M)Sites))as(Standalone & Pairs).
apply(YcNT start s(Ysk ext)0 M B Standalone Pairs);[destruct ext;reflexivity|exact At|apply N.le_0_l].
Qed.
End QaBf.

Module QaBg.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import Qoe QKx.
Import QcTG QcCe QF1.
Import QaAw.
Fixpoint lexical_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then[[]]else[]) ++
match p with
|Seq a b=>List.map(cons seq_first)(lexical_paths mark a)++List.map(cons seq_second)(lexical_paths mark b)
|If _ a b=>List.map(cons conditional_yes)(lexical_paths mark a)++List.map(cons conditional_no)(lexical_paths mark b)
|Dec _ _ _ b=>List.map(cons declaration_tail)(lexical_paths mark b)
|DecCall _ _ _ _ b=>List.map(cons binding_tail)(lexical_paths mark b)
|_=>[]end.
Lemma YiOD {F} ds mark p(s:state 64 F)q t:
mark q=true ->follows_route ds p s q t ->List.In ds(lexical_paths mark p).
Proof.
revert p s;induction ds as[|d ds IH];intros p s Mark Path.
- destruct Path as[-> _];destruct q;cbn[lexical_paths];rewrite Mark;left;reflexivity.
- destruct Path as(b & u & Child & _ & Next);specialize(IH b u Mark Next).
destruct d,p;try discriminate Child;injection Child as <-;cbn[lexical_paths];apply List.in_or_app;right;
first[apply List.in_map;exact IH|apply List.in_or_app;first[left;apply List.in_map;exact IH|right;apply List.in_map;exact IH]].
Qed.
Theorem YiOE {F} ds ext(row st:state 64 F):
follows_route ds YiH row(Ysk ext)st ->ds=Yc27 ext.
Proof.
intro Path;pose proof(YiOD ds(YeUv ext)YiH row(Ysk ext)st ltac:(destruct ext;reflexivity)Path)as In.
assert(Only:lexical_paths(YeUv ext)YiH=[Yc27 ext])by(destruct ext;vm_compute;reflexivity).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
End QaBg.

Module Qdja.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ Qaa QpS Qpk.
Import Qex Qkn Qll QKI QcTF.
Definition Yc3b {F} p(s:state 64 F):=forall ds ext st u,
follows_route ds p s(Ysk ext)st ->evaluate(Ysk ext,st)=(None,u) ->Yajm u.
Definition Ye3r {F}(t:state 64 F):=inactive(strlit "go")t \/Yajm t.
Definition Ya0L {F} p:=forall(s t:state 64 F),inactive(strlit "go")s ->Yc3b p s ->evaluate(p,s)=(None,t) ->Ye3r t.
Lemma YcEC {F} d p(s:state 64 F)b u:descend d p=Some b ->child_run p s b u ->Yc3b p s ->Yc3b b u.
Proof. intros H E P ds ext st last Path Run;apply(P(d::ds)ext st last);[exists b,u;auto|exact Run]. Qed.
Lemma YiF5 {F} p:QaP.framed(strlit "go")p=true ->@Ya0L F p.
Proof. intros H s t Z _ E;left;unfold inactive,Ya;rewrite(Ybl _ _ H _ _ _ E I);exact Z. Qed.
Lemma YfVG {F} ext:@Ya0L F(Ysk ext).
Proof. intros s t _ Post E;right;apply(Post[]ext s t);[split;reflexivity|exact E]. Qed.
Lemma YiGd {F} a b:QaP.framed(strlit "go")a=true ->@Ya0L F b ->@Ya0L F(Seq a b).
Proof.
intros H Next s t Z Post E;destruct(Ya3 _ _ _ _ E)as(u & A & B).
apply(Next u t);[unfold inactive,Ya;rewrite(Ybl _ _ H _ _ _ A I);exact Z|
eapply(YcEC seq_second(Seq a b)s b u);[reflexivity|apply seq_right_run,A|exact Post]|exact B].
Qed.
Lemma YiF8 {F} g a b:@Ya0L F a ->@Ya0L F b ->@Ya0L F(If g a b).
Proof.
intros A B s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(branch_run g a b s w G)as Edge;destruct(negb _).
- exact(A s t Z(YcEC conditional_yes(If g a b)s a s eq_refl Edge Post)E).
- exact(B s t Z(YcEC conditional_no(If g a b)s b s eq_refl Edge Post)E).
Qed.
Definition Ye3m(k:mlstring):=k<>strlit "go" /\k<>strlit "node" /\k<>strlit "key" /\k<>strlit "klen".
Lemma YfVE {F} (s t:state 64 F)k:Ye3m k ->Ye3r t ->Ye3r(YcP s t k).
Proof.
intros(G & Nn & K & L)[Z|(live & n & key & len & floor & N & Live & Tree & Key & Len & Slice & Cap)].
- left;apply YcI;assumption.
- right;exists live,n,key,len,floor;split;[now apply YcI|split;[exact Live|split;[exact Tree|split;[now apply YcI|split;[now apply YcI|exact(conj Slice Cap)]]]]].
Qed.
Lemma YiF0 {F} k sh e q:Ye3m k ->@Ya0L F q ->@Ya0L F(Dec k sh e q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate];destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-.
apply YfVE;[exact Bind|eapply Next;[| |exact R]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcEC declaration_tail(Dec k sh e q)s q _);[reflexivity|apply dec_run;eassumption|exact Post].
Qed.
Lemma YiFY {F} k sh f args q:Ye3m k ->@Ya0L F q ->@Ya0L F(DecCall k sh f args q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
apply YfVE;[exact Bind|eapply Next;[| |exact Body]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcEC binding_tail(DecCall k sh f args q)s q _);[reflexivity|eapply continuation_run;eassumption|exact Post].
Qed.
Theorem Yjg4 {F}:@Ya0L F YaVc.
Proof.
unfold YaVc,YiH,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[apply YiF5;reflexivity|exact(YfVG true)|exact(YfVG false)|apply YiGd;[reflexivity|]|
apply YiF8|apply YiF0;[repeat split;discriminate|]|apply YiFY;[repeat split;discriminate|]].
Qed.
Theorem Yhwq {F}(s t:state 64 F):Yc3b YiH s ->
evaluate(YiH,s)=(None,t) ->Ydgx t ->Yajm t.
Proof.
intros Post E Active;rewrite erase_reset_site in E,Post;destruct(Ya3 _ _ _ _ E)as(u & Reset & Tail).
assert(Sub:Yc3b YaVc u)by(eapply(YcEC seq_second(Seq(Assign Local(strlit "go") (Const(n2w 0)))YaVc)s YaVc u);[reflexivity|apply seq_right_run,Reset|exact Post]).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate].
assert(Z:inactive(strlit "go")(set_var(strlit "go")(ValWord(n2w 0))s))by(unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yjg4 _ t Z Sub Tail)as[Stop|Done];[|exact Done].
destruct Active as(w & Test & NZ);unfold inactive,Ya in Stop;cbn[Yff Yyv eval]in Test;rewrite Stop in Test;injection Test as <-;exfalso;apply NZ;reflexivity.
Qed.
End Qdja.

Module QauC.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QcCd QaAw QaBf.
Lemma YbgF {F} ds p(s:state 64 F)q t root start:
reached root start p s ->follows_route ds p s q t ->reached root start q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R Path;[destruct Path as[<- <-];exact R|].
destruct Path as(b & u & _ & Edge & Tail);eapply IH;[eapply reached_child;[exact R|exact Edge]|exact Tail].
Qed.
Theorem YhPd {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start YiH row ->Yajm row ->
follows_route(Yc27 false)YiH row(Ysk false)st ->evaluate(Ysk false,st)=(None,t) ->Yajm t.
Proof.
intros M B Pairs Seen(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling)Path Run.
pose proof(YbgF _ _ _ _ _ _ _ Seen Path)as At.
destruct(YdO9 start st false M At)as(parent & Top).
pose proof(YgLz start st false M B Pairs At)as Arenas.
destruct(YcNl row st[conditional_no;conditional_no;conditional_no;declaration_tail]_ Path)as(d & Prefix & Tail).
destruct(YcWq row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & Decl & _ & <-).
destruct(YbD1 _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf & ->).
destruct(YbD1 _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt & ->).
apply YbYf in E3 as Same;[|discriminate];destruct Same as(-> & _).
assert(Site:reached QG.entry_call start YaNv d).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply YbgF;[exact Seen|exact Prefix]|exact E1]|exact E2]|exact E3]. }
destruct(YgLv start d M B Site)as(k & n & lv & Ks & Ls & Level & Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as <-;rewrite Len in Ls;injection Ls as <-.
destruct(Tree node Member)as(_ & _ & Br);rewrite TagMem in Br;destruct(Br Nonzero NotLeaf NotExt)as(Room & _).
inversion Decl;subst.
match goal with H:eval _ _=Some ?v |- _=>destruct(Yfw7 _ key lv(w2n len)node scratchStart v Key Level Nd(proj2 KeySlice)Strict Room H)as(_ & _ & _ & idx & Ix & Small)end.
eapply(YgIV false _ t live node key len floor parent);[exact(YN _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member|exact Tree| | |exact KeySlice|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- split;[exists idx;exact(conj Ix Small)|change(theWord(memory d node)<>n2w 0 /\theWord(memory d node)<>n2w 1 /\theWord(memory d node)<>n2w 2);rewrite TagMem;auto].
Qed.
End QauC.

Module Qdjb.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QcCd QaAw QaBf.
Import QauC QYC Q89 QF1.
Theorem YiHN {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start YiH row ->Yajm row ->
follows_route(Yc27 true)YiH row(Ysk true)st ->evaluate(Ysk true,st)=(None,t) ->Yajm t.
Proof.
intros M B Pairs Seen(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling)Path Run.
pose proof(YbgF _ _ _ _ _ _ _ Seen Path)as At.
destruct(YdO9 start st true M At)as(parent & Top).
pose proof(YgLz start st true M B Pairs At)as Arenas.
destruct(YcNl row st YduA _ Path)as(d & Prefix & Tail).
destruct(YcWq row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & D1 & p4 & u4 & [= <-] & D2 & p5 & u5 & [= <-] & Bind & p6 & u6 & [= <-] & Cond & _ & <-).
destruct(YbD1 _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_ & ->).
destruct(YfCh _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt & ->).
destruct(Tree node Member)as(_ & Ext & _);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room & _).
assert(DispatchCode:code d=Yi).
{ unfold YacC in Prefix;destruct Prefix as(b & v1 & _ & P1 & b2 & v2 & _ & P2 & b3 & v3 & _ & P3 & b4 & v4 & _ & P4 & b5 & v5 & _ & P5 & _ & <-).
exact(Ye5 _ _ _ _(Ye5 _ _ _ _(Ye5 _ _ _ _(Ye5 _ _ _ _(Ye5 _ _ _ _(YN _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yi)by(exact(Ye5 _ _ _ _(Ye5 _ _ _ _ DispatchCode D1)D2)).
destruct(YoS _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)
as(b & ls & rt & val & z & (vs & Args & Look & Ticks) & Call & ->).
rewrite Cu in Look.
pose proof(YNZ(strlit "common_prefix_length")eq_refl vs b ls rt Look(set_locals ls(dec_clock u4))z _ Cu Call)as Obs.
assert(Memory:memory z=memory u4)by(exact(f_equal fst Obs)).
assert(Slice4:Yxs u4 key len floor)by(inversion D1;subst;inversion D2;subst;exact KeySlice).
pose proof(YaN3(set_locals ls(dec_clock u4))z b _ key len floor(fun _=>False)Call Slice4
ltac:(intros a _;rewrite Memory;reflexivity)ltac:(intros a _ Bad;exact Bad))as SliceZ.
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key.
pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
apply YbYf in Cond;[|discriminate];destruct Cond as(-> & _).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in
destruct(Ye4 v(eq_sym Sh))as(w & ->);clear Sh end.
eapply(YgIV true _ t live node key len floor parent);[exact(YN _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member| | | |exact SliceZ|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd.
- change(Yavb(memory z)live);rewrite Memory;exact Tree.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Len.
- split;[do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity|change(theWord(memory z node)=n2w 2);rewrite Memory;exact(eq_trans TagMem IsExt)].
Qed.
End Qdjb.

Module QaVT.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ Qaa QpS Qpk.
Import QcCd QaAw QaBf.
Import QKI QaBg Qdja Qdjb QauC.
Theorem YktA {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->Ye3n start.
Proof.
intros M Base Pairs row t Seen Inputs Run On;eapply(Yhwq row t);[|exact Run|exact On].
intros ds ext st u Path Push;pose proof(YiOE ds ext row st Path)as ->.
destruct ext;[exact(YiHN start row st u M Base Pairs Seen Inputs Path Push)|
exact(YhPd start row st u M Base Pairs Seen Inputs Path Push)].
Qed.
Theorem YgIo {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->(forall s,reached QG.entry_call start setter_body s ->YaZ5 s) ->
forall row,reached QG.entry_call start YiH row ->Yajm row.
Proof.
intros M B Pairs Trees row At;exact(Yksf start row M B Trees(YktA start M B Pairs)At).
Qed.
End QaVT.

Module QK5.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Definition Ycc1(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")|_=>false end.
Example trie_allocation_checks:
List.forallb(YaE Ycc1 YFF)(functions guestAst)=true /\
List.forallb(YaE Ycc1 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcIQ {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site Ycc1 YFF a=true ->
Ycc1 p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 trie_allocation_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YffD {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->Ycc1 p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaG(Ygm out)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIQ Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YcIQ Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcIQ YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcIQ mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YcIQ YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7C d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable Ycc1(proj2 trie_allocation_checks)p u T5 Mark)as(Val & Span).
assert(Floor:YaG(w2n YF)(globals u)).
{ destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF) (proj1 Mc)_ Ycc1(proj2 trie_allocation_checks)
Marks Pure(Y8z entry a b c M0 Base Mem Sha Sponge)p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
exists out;split;[|split;[exact Val|]];cycle 1.
- destruct Span as(h & H & Low & HighBound);destruct Floor as(h2 & H2 & Low2 & _);rewrite H in H2;injection H2 as <-.
exists h;split;[exact H|unfold Ygm;lia].
-
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QK5.

Module QJE.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Definition YcwH {F}(s:state 64 F)(handle:word 64):=exists hp root sec live out,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp /\Ygm out<=w2n handle /\(forall n,live n ->Ygm out<=w2n n) /\
holds(Y6S handle root sec)(memory s) /\Ybqm(w2n hp)(memory s)live /\Ygq live root.
Lemma YiZG {F}(s:state 64 F)handle:Ya s(strlit "m")handle ->YcwH s handle ->YaZ5 s.
Proof. intros H(hp & root & sec & live & out & Ptr & Hash & Rest);exists hp,handle,root,sec,live,out;auto. Qed.
End QJE.

Module Qdjc.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import QaUm.
Theorem YjJ6 {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists dst last,FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\Yo t last /\
w2n hp<=w2n dst /\w2n dst+16<=w2n last<=w2n Yy.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(Yc6m Yb3Z _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result Yb3Z hp(globals s))as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(YaB YbKn _ u t ret eq_refl Tail)as(b & Alloc & Next).
destruct(Yr6 u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(after_hash:=Yaa out(n2w 40))in *.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaB YbKo _ b t ret eq_refl Next)as(z & Key & End).
destruct(Yr6 b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)Ybhq=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbD k _(Ybw k 6)_ Q z t _ Cz End). }
exists after_hash,(Yaa after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yo;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qdjc.

Module QbIY.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import QiO Qdjc.
Example mpt_index_checks:
List.forallb(entry_ok(strlit "mpt_key_scratch")YsQ)(functions guestAst)=true /\
keeps_key(strlit "mpt_key_scratch")YsQ YDO=true /\
List.forallb(YaE Ychw Yctd)(functions guestAst)=true /\
excludes_site Ychw Yctd YDO=true /\
YjK[]YDO=true /\YhO YDO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc7B {F}(s t:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YBP,s)=(None,t) ->
exists out,w2n hp<=w2n out /\forall observer,
List.forallb(YaE observer writer_family)(functions guestAst)=true ->
forall p u,reached YDO t p u ->observer p=true ->
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\YaG(w2n out+16)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YjJ6(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out & last & Out & Last & Lo & End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_index_checks as(Closed & Safe & Ex & Pure & Marks & Writes).
split;[rewrite(proj2(Yam _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(Ym0 YDO _(w2n out+16)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End QbIY.

Module QanQ.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Definition Yb04(p:prog 64):=match p with DecCall k _ f _ _=>
((bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")) ||(bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word"))|_=>false end.
Example index_workspace_checks:
List.forallb(YaE Yb04 YFF)(functions guestAst)=true /\
List.forallb(YaE Yb04 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbbE {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site Yb04 YFF a=true ->
Yb04 p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem Ybtc {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->Yb04 p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaG(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YbbE Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YbbE Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbbE YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbbE mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YbbE YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7B d e hp(proj1 Md)Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable Yb04(proj2 index_workspace_checks)p u T5 Mark)as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QanQ.

Module QapS.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QanQ QJE Qfk QCs Qbc.
Definition YcPd {F}(s:state 64 F)h:=exists hp out dst,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\w2n dst+16<=w2n h /\holds(Y6S h(n2w 0)(n2w 0))(memory s).


Theorem YjLY {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_new)s ->
Ya s(strlit "root_node")(n2w 0) ->Ya s(strlit "secured")(n2w 0) ->
evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->exists h,ret=ValWord h /\YcPd t h.
Proof.
intros M B Site R S Run.
destruct(YffD start s(Yh guestFn_mpt_new)M B eq_refl Site)as(out & _ & Hash & hp & Ptr & Low & Hi).
destruct(Ybtc start s(Yh guestFn_mpt_new)M B eq_refl Site)as(dst & _ & Key & hp2 & Ptr2 & IndexLow & _).
rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(YaXg s t hp _ _ ret(YN _ _(proj1 M)_ _ Site)Ptr Hi R S Run)as((Ret & Room & _ & G & _) & Handle).
exists hp;split;[exact Ret|exists(Yaa hp(n2w 16)),out,dst;rewrite G,!FLOOKUP_UPDATE].
exact(conj eq_refl(conj Hash(conj Key(conj Room(conj Low(conj IndexLow Handle)))))).
Qed.
End QapS.

Module QamS.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Definition Ydz7:=match Yh guestFn_build_mpt_indexed with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Yawf:=match Ydz7 with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Yf8X(p:prog 64):=match p with Dec i _ _(Seq(While _(DecCall k _ f _ _))_)=>
bool_decide(i=strlit "i") &&bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Example installed_index_init:unique_route[binding_tail]Yf8X Ydz7 Yawf.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QapS.
Theorem Yb7H {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yawf st ->
exists handle,Ya st(strlit "m")handle /\YcPd st handle.
Proof.
intros M B At;destruct(Ye9 _ _ _ _ _ _ installed_index_init(proj1 M)At)as(s & Site & p & u & [= <-] & Edge & _ & <-).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YoS _ _ _ _ _ _ _ _ _ _ installed_index_init C Edge)as(pc & ls & rt & v & z & Enter & Run & ->).
destruct Enter as(vs & Args & Look & Pos);cbn[OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
assert(Look0:=Look);unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Entry:reached QG.entry_call start(Yh guestFn_mpt_new)entry).
{ eapply reached_child;[exact Site|apply bound_run with(rt:=One);eexists;split;[reflexivity|exact(conj Look0 Pos)]]. }
assert(Root:Ya entry(strlit "root_node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sec:Ya entry(strlit "secured")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YjLY start entry z _ M B Entry Root Sec Run)as(handle & -> & Owned).
exists handle;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Owned].
Qed.
End QamS.

Module QawH.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QaEq QauC.
Lemma YfzG {F}(s:state 64 F)h k a b c d ls rt:
code s=Yi ->Ya s k h ->YcwH s h ->
QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->
YaZ5(set_locals ls(dec_clock s)).
Proof.
intros C H Own(vs & Args & Look & _);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,YaGw in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
apply(YiZG _ h);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Own].
Qed.
End QawH.

Module Qaj7.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Definition indexed_set_call:=match YkH with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark YkH indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition Yur:=match Yawf with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.


Import QawH QauC.
Definition YbsK:=match indexed_set_call with panLang.Call _ _ args=>args|_=>[]end.
End Qaj7.

Module QLd.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QanQ QJE Qfk QCs Qbc.
Import QapS.
Definition YbIf {F}(s:state 64 F)h:=exists hp out dst root sec live,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(Y6S h root sec)(memory s) /\Ybqm(w2n hp)(memory s)live /\Ygq live root.


Lemma Yi9S {F}(s:state 64 F)h:YbIf s h ->YcwH s h.
Proof.
intros(hp & out & dst & root & sec & live & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Tree & Valid).
exists hp,root,sec,live,out;split;[exact Ptr|split;[exact Hash|split;[exact Room|split;[exact Low|split;[intros n In;pose proof(NodeLow n In);lia|exact(conj Handle(conj Tree Valid))]]]]].
Qed.
Theorem Yi8E {F}(s t:state 64 F)h dst w ret:
code s=Yi ->YbIf s h ->YaG(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y4M,s)=(Some(panSem.Return ret),t) ->YbIf t h.
Proof.
intros C(hp & out & d & root & sec & live & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Tree & Valid)
(hp2 & P2 & _ & Hi)Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp)as Limit;destruct(YaZw s t dst w ret C D W ltac:(lia)E)as(k & B & _ & G & Outside).
exists hp,out,dst,root,sec,live;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(Y6S h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[|exact Valid]].
eapply(holds_local(Yenq hp live));[|exact Tree].
intros a(_ & n & In & [->|[->|(i & Idx & ->)]]);apply Outside;right;pose proof(NodeLow n In)as Above;
destruct(Tree n In)as(Header & _);assert(Cap:w2n Yy+176<dimword 64)by(vm_compute;reflexivity);
[lia|rewrite Yq by lia;lia|unfold Qtq.slot_address;rewrite Yq by lia;lia].
Qed.
End QLd.

Module Qa3V.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Lemma YiOO {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkH row ->
Ya row(strlit "m")h ->Ya row(strlit "i")i ->YbIf row h ->
follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->
Ya st(strlit "m")h /\YbIf st h.
Proof.
intros M B Seen H Ix Own(b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(Ybtc start row YkH M B eq_refl Seen)as(dst & _ & Key & Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(Yi8E entry z h dst i val C Own Floor Key D W Run)].
Qed.
Theorem Yi99 {F}(start head row st:state 64 F)h ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yur head ->
Ya head(strlit "m")h ->YbIf head h ->
child_run Yur head YkH row ->follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->
QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt ->
YaZ5(set_locals ls(dec_clock st)).
Proof.
intros M B Seen H Forest Edge Path Enter.
pose proof(reached_child _ _ _ _ _ _ Seen Edge)as Row;pose proof(YbgF _ _ _ _ _ _ _ Row Path)as Site.
assert(W:exists i,Ya row(strlit "i")i).
{ inversion Edge;subst.
match goal with G:eval head _=Some(ValWord _) |- _=>
cbn[eval]in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[i]| |]|]eqn:Ix;try discriminate G;exists i;exact Ix end. }
assert(L:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(Fo:YbIf row h)by(inversion Edge;subst;exact Forest).
destruct W as(i & Ix);destruct(YiOO start row st h i M B Row ltac:(unfold Ya;rewrite L;exact H)Ix Fo Path)as(Hm & Ready).
eapply(YfzG st h(strlit "m"));[exact(YN _ _(proj1 M)_ _ Site)|exact Hm|exact(Yi9S _ _ Ready)|exact Enter].
Qed.
End Qa3V.

Module Qafr.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.


Lemma Ybu3 {F} k sh f args q(s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=YcP s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Qafr.

Module Qcp1.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V.
Import Qafr.
Definition Yf88(p:prog 64):=match p with DecCall k _ f _(Seq a _)=>bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word") &&indexed_set_mark a|_=>false end.
Definition Ydz4(p:prog 64):=match p with While _ row=>Yf88 row|_=>false end.
Definition Yf9a:=match Yawf with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yi83(p:prog 64):=match p with Seq w _=>Ydz4 w|_=>false end.
Example indexed_loop_sites:YAm Ydz4(Yi6 Ydz4)Yl2 /\
YeS(Yi6 Ydz4)QG.entry_call=[Yf9a;Yur] /\
unique_route[declaration_tail]Yi83 Yawf Yf9a.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example index_loop_parents:Ypz Yf88 Yur.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qcp1.

Module QYD.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QauC.
Import Qa3V QbN.
Import Qcp1 Qafr QDv QawH.
Definition YfjS(p:prog 64):=match p with panLang.Call _ _[Var Local k;_;_;_;_]=>
bool_decide(k=strlit "state_mpt") ||bool_decide(k=strlit "mpt")|_=>false end.
Example all_setter_call_classes:
forallb(fun p=>indexed_set_mark p ||YfjS p)(YeS(Ybcf(strlit "mpt_set"))QG.entry_call)=true /\
YeS indexed_set_mark QG.entry_call=[indexed_set_call].
Proof. vm_compute;split;reflexivity. Qed.
Definition Ycd2 {F}(start:state 64 F):=forall kind k a b c d s,
k=strlit "state_mpt" \/k=strlit "mpt" ->
reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->
exists h,Ya s k h /\YcwH s h.
End QYD.

Module QQ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QiQ QaB Qpk.
Definition YaKS:=match Yapc with Dec _ _ _(Seq _ tail)=>tail|_=>Skip end.
Lemma YaZ6 {F}(s t:state 64 F)handle newroot ret:
Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->
evaluate(YaKS,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ret=ValWord(n2w 0) /\forall a,memory t a=if decide(a=handle)then Word newroot else memory s a.
Proof.
intros Hm Root E.
change(evaluate(Seq(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))_ s t ret eq_refl E)as(mid & Write & End).
destruct(header_store s mid(strlit "m")handle 0(Var Local(strlit "root"))newroot Hm Root Write)as(_ & Globals & Cells).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
split;[exact Globals|split;[reflexivity|intro a;change(memory mid a=if decide(a=handle)then Word newroot else memory s a);rewrite Cells,(proj1 WORD_ADD_0);reflexivity]].
Qed.
End QQ6.

Module QWw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Import Qnk Qdr QbmO QWG.
Import Qab QWW Qat Qag QeS.
Import Qb1N.
Lemma YcV1 {F}(s t:state 64 F)hp nib nlen ptr len ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1).
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "vptr")ptr /\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & P & L);destruct(YdDp entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind & Field & Length).
exact Kind.
Qed.
End QWw.

Module QW7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaL Qxy QTn Qjd.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import Qfx QhP QaC QmZ QU Qaxl QYC QGW Qe5 QCF Qtq Qm2 QAW Qak QbN QaJ QaY QaX QaP.
Import QbWd QRd QEe QAJ QQ.
Import Parameters.
Import Qnk Qdr QbmO QWG.
Import Qab QWW Qat Qag QeS.
Lemma Yess {F}(s t:state 64 F)hp nib nlen child ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 2) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C Hp Nib Nlen Ch Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(YdK _ _(n2w 56)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp /\Ya entry(strlit "nib")nib /\Ya entry(strlit "nlen")nlen /\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & ChE);destruct(YiGV entry u hp nib nlen child ret Nd Ni Nl ChE Tail)as(Kind & Field).
exact(conj Kind Field).
Qed.
End QW7.

Module QbfB.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Example key_preserves_workspaces:call_global_check(strlit "mpt_key_scratch")(preserves_key(strlit "mpt_key_scratch")16)(Yh guestFn_mpt_nibble_key)=true /\
call_global_check(strlit "mpt_hash_scratch")(preserves_key(strlit "mpt_hash_scratch")16)(Yh guestFn_mpt_nibble_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbfB.

Module Q28.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QanQ QawH QauC.
Import Qa3V.

Import QLd.
Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Definition Y2g:=match Yapc with Dec _ _ _(Seq arm _)=>arm|_=>panLang.Skip end.


Lemma YaZo {F} k sh f args q(s t:state 64 F)ret:
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(Some(panSem.Return ret),last) /\t=YcP s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Q28.

Module QaqJ.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QOW Qfe.
Import QamR QadM QafX Qfx QkC Qkn Qex Qll QbN Qag Qcv.
Import Q28.
Definition YCc:=match Y2g with If _ _ p=>p|_=>panLang.Skip end.
End QaqJ.

Module QwB.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Inductive trie_block_kind:=hashed_block|leaf_block|extension_block|branch_block.
Definition Yde kind:N:=match kind with hashed_block=>32|leaf_block=>64|extension_block=>56|branch_block=>176 end.
Definition YnA kind:word 64:=n2w(match kind with hashed_block=>0|leaf_block=>1|extension_block=>2|branch_block=>3 end).
Definition YjG(limit:N)(live:word 64->Prop)(kind:word 64->trie_block_kind):=
(forall n,live n ->w2n n+Yde(kind n)<=limit) /\
(forall a b,live a ->live b ->a<>b ->w2n a+Yde(kind a)<=w2n b \/w2n b+Yde(kind b)<=w2n a).
Definition Yg6(kinds:word 64->trie_block_kind)base newkind n:=if decide(n=base)then newkind else kinds n.
Lemma Yeac live kinds base hi k:YjG(w2n base)live kinds ->w2n base+Yde k<=hi ->
YjG hi(fun x=>live x \/x=base)(Yg6 kinds base k).
Proof.
intros(Fit & Sep)Room;assert(Old:forall n,live n ->Yg6 kinds base k n=kinds n).
{ intros n In;unfold Yg6;destruct(decide _)as[->|];[|reflexivity].
specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia. }
assert(New:Yg6 kinds base k base=k)by(unfold Yg6;destruct(decide _);congruence).
split.
- intros n[In| ->];[rewrite Old by exact In;specialize(Fit _ In);lia|now rewrite New].
- intros a b[A| ->] [B| ->]Ne;[rewrite !Old by assumption;exact(Sep a b A B Ne)|rewrite Old,New by assumption;left;exact(Fit a A)|rewrite New,Old by assumption;right;exact(Fit b B)|contradiction].
Qed.
Definition YaeC kinds live a:=exists n:word 64,live n /\(a=n \/match kinds n with
|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qtq.slot_address n i|_=>False end).
Definition YGP(live:word 64->Prop) (kind:trie_block_kind) (m:YxR)n:=match kind with
|extension_block=>Ygq live(theWord(m(n+n2w 48)%w))
|branch_block=>forall i,i<16 ->Ygq live(YmR m n i)|_=>True end.
Definition Yli(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YaeC kinds live;holds:=fun m=>forall n,live n ->theWord(m n)=YnA(kinds n) /\YGP live(kinds n)m n|}.
intros m m' Same Graph n In;destruct(Graph n In)as(Tag & Edges);split;[rewrite Same;[exact Tag|exists n;tauto]|].
destruct(kinds n)eqn:Kind;cbn[YGP]in *;try exact I.
- rewrite Same;[exact Edges|exists n;split;[exact In|right;rewrite Kind;reflexivity]].
- intros i Lt;unfold YmR;rewrite Same;[exact(Edges i Lt)|exists n;split;[exact In|right;rewrite Kind;exists i;auto]].
Defined.
Lemma Yg4x limit kinds live m:YjG limit live kinds ->holds(Yli kinds live)m ->Ybqm limit m live.
Proof.
intros(Fit & _)Graph n In;destruct(Graph n In)as(Tag & Edges);specialize(Fit n In);rewrite Tag.
destruct(kinds n);cbn[Yde YGP]in *;split;[lia| |lia| |lia| |lia|];split;
first[discriminate|intros;split;assumption|intros _ Bad;exfalso;apply Bad;reflexivity|intros Bad;exfalso;apply Bad;reflexivity|intros _ _ Bad;exfalso;apply Bad;reflexivity].
Qed.
End QwB.

Module Qat6.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Import QwB QiQ QaX Qfk QaB.
Lemma Yat3 k n(a:word 64):w2n n+Yde k<=dimword 64 ->
(a=n \/match k with extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qtq.slot_address n i|_=>False end) ->
w2n n<=w2n a /\w2n a+8<=w2n n+Yde k.
Proof.
intros Fit[->|Edge];[destruct k;cbn;lia|];destruct k;cbn[Yde]in *;try contradiction.
- subst a;rewrite Yq by lia;lia.
- destruct Edge as(i & Lt & ->);unfold Qtq.slot_address;rewrite Yq by lia;lia.
Qed.
Lemma YjrF limit kinds live n:
limit<=dimword 64 ->YjG limit live kinds ->live n ->kinds n=leaf_block ->
Yh8(cells(Yli kinds live))(fun a=>a=(n+n2w 48)%w \/a=(n+n2w 56)%w).
Proof.
intros Lim(Fit & Sep)In K a(b & Is & Edge)W.
pose proof(Fit n In)as Ncap;rewrite K in Ncap;cbn[Yde]in Ncap.
destruct(decide(b=n))as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|[]];destruct W as[Eq|Eq];apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- pose proof(Yat3(kinds b)b a ltac:(specialize(Fit b Is);lia)Edge)as Range.
destruct(Sep b n Is In Ne)as[Before|After];try rewrite K in After;cbn[Yde]in *;
destruct W as[->| ->];rewrite Yq in Range by lia;lia.
Qed.
Definition YbjK:=Seq(panLang.Store(increment(strlit "node")(n2w 48))(Var Local(strlit "vptr")))
(Seq(panLang.Store(increment(strlit "node")(n2w 56))(Var Local(strlit "vlen")))(panLang.Return(Var Local(strlit "node")))).




Theorem YjDB {F}(s t:state 64 F)limit kinds live n ptr len ret:
limit<=dimword 64 ->YjG limit live kinds ->live n ->kinds n=leaf_block ->
holds(Yli kinds live)(memory s) ->
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YbjK,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\holds(Yli kinds live)(memory t).
Proof.
intros Lim Blocks In K Own N P L E;unfold YbjK in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q s t ret eq_refl E)as(u & W1 & Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q u t ret eq_refl Rest)as(v & W2 & End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1 & G1 & S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2 & G2 & S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(Yly v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
eapply(Y1c(Yli kinds live)_(memory s)(memory v));[|exact(YjrF limit kinds live n Lim Blocks In K)|exact Own].
intros a No;rewrite S2,S1;repeat destruct(decide _);intuition congruence.
Qed.
End Qat6.

Module QUO.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QanQ QJE Qfk QCs Qbc.
Import QapS.
Import QLd QwB Qat6.
Definition Yf9v {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(Y6S h root sec)(memory s) /\YjG(w2n hp)live kinds /\holds(Yli kinds live)(memory s) /\Ygq live root.


Lemma Yi9Y {F}(s:state 64 F)h:Yf9v s h ->YbIf s h.
Proof.
intros(hp & out & dst & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Handle & Blocks & Graph & Child).
exists hp,out,dst,root,sec,live;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj Handle(conj(Yg4x _ _ _ _ Blocks Graph)Child))))))))).
Qed.
End QUO.

Module Qbec.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Lemma Yf9w hp kinds live out:YjG(w2n hp)live kinds ->
(forall n,live n ->Ygm out<=w2n n) ->
owned_below(Yli kinds live)hp /\YxZ(Yli kinds live)Yc3 Yc2 out.
Proof.
intros(Fit & _)Above.
assert(Range:forall a,cells(Yli kinds live)a ->Ygm out<=w2n a /\w2n a+8<=w2n hp).
{ intros a(n & In & Edge);specialize(Fit n In);specialize(Above n In).
destruct(Yat3(kinds n)n a ltac:(pose proof(w2n_lt hp);lia)Edge);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YbBv;intros a R;exact(proj1(Range a R))].
Qed.
End Qbec.

Module QcCf.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Import QwB QiQ QaX Qfk QaB.
Import Qat6.
Theorem YjDA {F}(s t:state 64 F)n ptr len ret:
Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YbjK,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros N P L E;unfold YbjK in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q s t ret eq_refl E)as(u & W1 & Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q u t ret eq_refl Rest)as(v & W2 & End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1 & G1 & S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2 & G2 & S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(Yly v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
intros a A B;change(memory v a=memory s a);rewrite S2,S1;repeat destruct(decide _);congruence.
Qed.
End QcCf.

Module Qq9.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Import QwB QiQ QaX Qfk QaB.
Import Qat6 QoF Qat QaC.
Definition YTr:=match Yh guestFn__insert_into_leaf with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Lemma YaoU {F} g p(s t:state 64 F)ret:
evaluate(If g p panLang.Skip,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);discriminate].
Qed.
Theorem Ye1W {F}(s t:state 64 F)limit kinds live n ptr len ret:
code s=Yi ->limit<=dimword 64 ->YjG limit live kinds ->live n ->kinds n=leaf_block ->
holds(Yli kinds live)(memory s) ->Ya s(strlit "node")n ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YTr,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\holds(Yli kinds live)(memory t).
Proof.
intros C Lim Blocks In K Graph Nd P L Run;apply YaoU in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply YaoU in Tail;rewrite C in Look.
pose proof(YNZ(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YjDB entry u limit kinds live n ptr len ret Lim Blocks In K ltac:(rewrite Gz;exact Graph)
(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Tail)as(R & G & Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|exact Post]].
Qed.
End Qq9.

Module QaXH.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import Qm2.
Import QwB QiQ QaX Qfk QaB.
Import Qat6 QoF Qat QaC.
Import QcCf Qq9.
Theorem YdSZ {F}(s t:state 64 F)n ptr len ret:
code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(YTr,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros C Nd P L Run;apply YaoU in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply YaoU in Tail;rewrite C in Look.
pose proof(YNZ(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YjDA entry u n ptr len ret
(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Tail)as(R & G & Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|]].
intros a A B;change(memory u a=memory s a);rewrite(Post a A B),Gz;reflexivity.
Qed.
End QaXH.

Module Qaa0.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.

Import QwB Qat6 QWw QRd Qm2.
Lemma Yf9Z live more k m n:(forall x,live x ->more x) ->YGP live k m n ->YGP more k m n.
Proof.
intros Grow Edges;destruct k;cbn[YGP]in *;try exact I.
- destruct Edges as[Zero|In];[left;exact Zero|right;now apply Grow].
- intros i Lt;destruct(Edges i Lt)as[Zero|In];[left;exact Zero|right;now apply Grow].
Qed.
Lemma YeT5 {F}(s t:state 64 F)base kinds live k ret:
YjG(w2n base)live kinds ->holds(Yli kinds live)(memory s) ->
YZs s t base(Yde k)ret ->theWord(memory t base)=YnA k ->
YGP(fun x=>live x \/x=base)k(memory t)base ->
let next:=Yaa base(n2w(Yde k))in let more:=fun x=>live x \/x=base in let ks:=Yg6 kinds base k in
YjG(w2n next)more ks /\holds(Yli ks more)(memory t).
Proof.
intros Bounds Old(_ & Room & Limit & G & Outside)Tag Edges next more ks.
pose proof(Yeac live kinds base(w2n next)k Bounds Room)as B;split;[exact B|].
assert(Kept:holds(Yli kinds live)(memory t)).
{ apply(holds_local _(memory s)(memory t));[|exact Old].
intros a(n & In & Edge);destruct Bounds as(Fit & _);specialize(Fit n In).
pose proof(Yat3(kinds n)n a ltac:(pose proof(w2n_lt base);lia)Edge)as Range;apply Outside;left;lia. }
intros n[In| ->].
- assert(Ne:n<>base)by(intro Eq;subst;destruct Bounds as(Fit & _);specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia).
unfold ks,Yg6;destruct(decide _)as[Bad|_];[contradiction|].
destruct(Kept n In)as(T & E);split;[exact T|eapply Yf9Z;[intros;left;eassumption|exact E]].
- unfold ks,Yg6;destruct(decide _)as[_|Bad];[exact(conj Tag Edges)|contradiction].
Qed.
Theorem Yf1y {F}(start s t:state 64 F)base kinds live nib nlen ptr len ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
YjG(w2n base)live kinds ->holds(Yli kinds live)(memory s) ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=Yg6 kinds base leaf_block in
YjG(w2n(Yaa base(n2w 64)))more ks /\holds(Yli ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl V L E;destruct(YSf start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp & Hp & _ & Lim & _).
rewrite Ptr in Hp;injection Hp as <-;pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Sc:YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
apply(YeT5 s t base kinds live leaf_block ret Blocks Graph(Yado s t base ret C Ptr Lim Sc E));[rewrite(YcV1 s t base nib nlen ptr len ret C Ptr Ni Nl V L E);reflexivity|exact I].
Qed.
End Qaa0.

Module Qad3.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.

Import QwB Qat6 QWw QRd Qm2.
Import Qaa0 QWW QW7 QbmO Qdr QWG.
Theorem YhOV {F}(start s t:state 64 F)base kinds live ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
YjG(w2n base)live kinds ->holds(Yli kinds live)(memory s) ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=Yg6 kinds base branch_block in
YjG(w2n(Yaa base(n2w(Yde branch_block))))more ks /\holds(Yli ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Run;destruct(YSf start s(Yh guestFn_node_new_branch)M B eq_refl At)as(hp & Hp & _ & Lim & Al).
rewrite Ptr in Hp;injection Hp as <-;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ycs1 s t base ret C Ptr Lim Al Run)as(Tag & Kids).
apply(YeT5 s t base kinds live branch_block ret Blocks Graph(Yaqk s t base ret C Ptr Lim Al Run));[rewrite Tag;reflexivity|].
intros i Lt;left;unfold YmR,Qtq.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Kids by lia;reflexivity.
Qed.
Theorem YfWI {F}(start s t:state 64 F)base kinds live nib nlen child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
YjG(w2n base)live kinds ->holds(Yli kinds live)(memory s) ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->Ygq live child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=Yg6 kinds base extension_block in
YjG(w2n(Yaa base(n2w(Yde extension_block))))more ks /\holds(Yli ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl Ch Valid Run;destruct(YSf start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp & Hp & _ & Lim & Al).
rewrite Ptr in Hp;injection Hp as <-;pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Sc:YBo(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(Yess s t base nib nlen child ret C Ptr Ni Nl Ch Run)as(Tag & Link).
apply(YeT5 s t base kinds live extension_block ret Blocks Graph(YaNP s t base ret C Ptr Lim Sc Run));[rewrite Tag;reflexivity|].
cbn[YGP];rewrite Link;exact(YjQu live base child Valid).
Qed.
End Qad3.

Module QcTH.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QaIF QaRC QaBP.

Theorem YgwH {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:
mapped start ->reached QG.entry_call start YaPQ s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
w2n p+w2n n<=w2n limit ->evaluate(YaPQ,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached QG.entry_call start Yanu u /\evaluate(Yanu,u)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\globals u=globals s /\Ya u(strlit "p")p /\Ya u(strlit "o_npr")(n2w 16) /\
Ya u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit /\
Ya u(strlit "len")n /\w2n wit<=w2n n.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaB YaXy Yb5e s t ret eq_refl E)as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(YcLd s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit & F0 & F1 & Bound).
assert(WitBound:w2n wit<=w2n n).
{ destruct(YbI _ _ _ _ _ Check Logic.I)
as(vs & pc & ls & sh & val & z & A & Look & Call & _ & Z).
rewrite Args in A;injection A as <-.
unfold lookup_code in Look;rewrite C,offsets_lookup in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb1H entry z scratch(n2w 16)n 2 1 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(value & Cell & _ & Hi).
pose proof(Yg9O entry z _ C Call)as Data.
change(memory s(scratch+n2w 8)%w=panSem.Word value)in Cell.
rewrite Z in F1;change(memory z(scratch+n2w 8)%w=panSem.Word wit)in F1.
rewrite(f_equal fst Data:memory z=memory s),Cell in F1;injection F1 as <-;exact Hi. }
pose proof(Ydf _(YbP 5)YaXy eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "p")YaXy eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Yb5e a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Y7A _ _ _ _ _ _ _ _ _ Ra Run)as(v & last & Read & R1 & Run1 & M1).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as <-.
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 Run1)as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in * end.
destruct(Yhm _ _ _ Read2)as(w & ->).
assert(Addr:eval b(Yaw1 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ym5 b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yav;[discriminate|apply Yav;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yav;[discriminate|apply YaS]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply YaS|split;[exact Bound|]].
split;[|exact WitBound].
unfold en,b;apply Yav;[discriminate|apply Yav;[discriminate|]].
unfold Ya;rewrite(QaP.Ybl(strlit "len")YaXy eq_refl _ _ _ Check Logic.I);exact Len.
Qed.
End QcTH.

Module Qa2N.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QcTH.

Theorem Ygwx {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:
mapped start ->reached QG.entry_call start YaPQ s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
w2n p+w2n n<=w2n limit ->evaluate(YaPQ,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached QG.entry_call start Yanu u /\evaluate(Yanu,u)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\globals u=globals s /\Ya u(strlit "p")p /\Ya u(strlit "o_npr")(n2w 16) /\
Ya u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room Run.
destruct(YgwH start s t scratch p n si limit ret M R Sc Hp P Len Low Fit Room Run)
as(u & last & wit & At & Eval & Data & G & Ptr & Npr & Wit & Bound & _).
exists u,last,wit;exact(conj At(conj Eval(conj Data(conj G(conj Ptr(conj Npr(conj Wit Bound))))))).
Qed.
End Qa2N.

Module QcCg.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbkT QbkS Qad QbP Qa1I QdK QaS Qab.
Theorem YlQg {F}(start s t:state 64 F)si rq hp scratch ret:
mapped start ->reached QG.entry_call start YaOK s ->Ya s(strlit "si")si ->Yo s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->
w2n rq+80<=w2n hp ->w2n hp<=w2n Yy ->evaluate(YaOK,s)=(Some(panSem.Return ret),t) ->
YaG(w2n hp)(globals t) /\
(forall off,off<40 ->memory t(si+n2w off)%w=memory s(si+n2w off)%w) /\
(forall off,off+8<=80 ->memory t(rq+n2w off)%w=memory s(rq+n2w off)%w).
Proof.
intros M At Si H Sc Low Room Span Cap E.
assert(Bound:w2n hp<dimword 64)by apply w2n_lt.
split;[exact(Yp8 _(Ytr(w2n hp))_(decoder_heap_sound(w2n hp))YaOK ltac:(vm_compute;reflexivity)
s t _(path_mapped _ _ _ _ M At)ltac:(exists hp;split;[exact H|lia])E Logic.I)|].
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n si+40 \/ w2n si+96<=w2n a) ->memory t a=memory s a).
{ intros a Above Below Sep;apply(YlPv F start s t si a scratch ret M At);[|lia|exact Above|exact Sep|exact E].
split;[exact Si|];split;[intros key sh Bad;discriminate Bad|];split;[exact Sc|exists hp;auto]. }
split;intros off O;apply Keep;rewrite Yq by lia;lia.
Qed.
End QcCg.
